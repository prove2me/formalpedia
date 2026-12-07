-- Prove2me | Theorems.hex_6c.hex_8b.Thm_IntrinsicCutCost_theorem_7_2
-- name    : IntrinsicCutCost.theorem_7_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:35.623701+00:00
-- url     : https://prove2.me/theorems/6c8bb7e2-4941-5b6d-8297-7645f31c7a50
-- title:
--   Theorem 7.2: adaptive extraction at every grid width
-- statement:
--   Let $w,\delta$ be fixed positive integers. There is a constant $K_{w,\delta}$ such that for every commuting signed Pauli presentation of a stabilizer group (not containing $-I$) on $n\ge1$ data qubits whose checks are nonempty, of weight at most $w$, with at most $\delta$ checks incident on each data qubit, and for every full nearest-neighbour $\ell\times\ell$ grid with $N=\ell^2\ge n$, there are a fixed placement of the data and an exact extraction circuit of Definition 2.2 with
--
--   $$
--   \operatorname{depth}(C)\le K_{w,\delta}\max\Big\{1,\frac n{\sqrt N}\Big\}.
--   $$
--
--   The circuit uses product ancillas, nearest-neighbour Clifford gates, one-qubit measurements and resets, and free classical feedforward, and each data label has the same physical site at input and output. The same conclusion holds on full $a\times b$ grids with $a\le b\le\varkappa a$, with a constant depending also on $\varkappa$. The placement is chosen before execution; the bound is not asserted for every prescribed placement.
--
--   **Formalization Note** The grid side $L$ of the paper is renamed $\ell$ (the letter $L$ denotes regions elsewhere) and the aspect ratio is $\varkappa$. The constant is quantified before the code, $n$, $N$ and the presentation.
--
--   Differences from the source:
--   - reading: depth(C) = O_{w,δ}(max{1, n/√N}) → ∃ K > 0 depending only on (w, δ) (resp. (w, δ, ϰ)) with depth(C) ≤ K max{1, n/√N} for all n, N and presentations; reason: the meaning of O_{w,δ}; the proof supplies explicit constants
--   - reading: one-qubit measurements → one-qubit Pauli measurements (together with one-qubit Clifford gates and resets); reason: the measurements of the compiler are X and Z readouts of Clifford circuits
--   - encoding: grid side L, aspect ratio κ → ℓ and ϰ; reason: the letters L and κ are used for regions and for κ(S, G_hw)
--   - reading: a commuting signed Pauli presentation → a commuting signed check list whose signed group does not contain −I (Π₀ ≠ 0, `C.Valid`); reason: the standing convention of Section 2.1, p. 11: a stabilizer group does not contain −I
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Theorem 7.2, eq. (7.2), pp. 29-30; Appendix E, pp. 62-65

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_b3.hex_18.Def_IntrinsicCutCost_Clifford

namespace IntrinsicCutCost

open Matrix

/-- Theorem 7.2 (arXiv:2609.39705v2, pp. 29-30, eq. (7.2)): for fixed positive integers `w, δ`
there is a constant `K_{w,δ}` such that for every commuting signed Pauli presentation (of a
stabilizer group, i.e. not containing `−I`) on `n ≥ 1` data qubits with nonempty checks of weight
at most `w` and at most `δ` checks per qubit, and every full nearest-neighbour `ℓ × ℓ` grid with
`N = ℓ² ≥ n`, some fixed data placement admits an exact extraction circuit of Definition 2.2
(product ancillas, nearest-neighbour Clifford gates, one-qubit measurements and resets, free
feedforward, data returned to their sites) with `depth(C) ≤ K_{w,δ} max{1, n/√N}`; the same holds
on full `a × b` grids with `a ≤ b ≤ ϰ a`, with a constant depending also on `ϰ`.  (The grid side
`L` of the paper is renamed `ℓ`; the aspect ratio is `ϰ`.) -/
theorem theorem_7_2 (w δ : ℕ) (hw : 1 ≤ w) (hδ : 1 ≤ δ) :
    (∃ Kc : ℝ, 0 < Kc ∧ ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
      1 ≤ Fintype.card D → C.Commuting → C.Valid → (∀ j, (bsupp (C.bin j)).Nonempty) →
      C.WeightLE w → C.IncidenceLE δ →
      ∀ ℓ : ℕ, Fintype.card D ≤ ℓ ^ 2 →
        ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)),
          c.IsExact C ∧ c.AllPrims CompilerGates ∧
          (c.depth : ℝ) ≤ Kc * max 1 ((Fintype.card D : ℝ) / Real.sqrt (ℓ ^ 2 : ℝ))) ∧
    ∀ ϰ : ℝ, 1 ≤ ϰ →
      ∃ Kc : ℝ, 0 < Kc ∧ ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
        1 ≤ Fintype.card D → C.Commuting → C.Valid → (∀ j, (bsupp (C.bin j)).Nonempty) →
        C.WeightLE w → C.IncidenceLE δ →
        ∀ a b : ℕ, a ≤ b → (b : ℝ) ≤ ϰ * a → Fintype.card D ≤ a * b →
          ∃ (pos : D ↪ Fin a × Fin b) (c : HwCircuit (gridGraph a b) pos (Fin C.r → ZMod 2)),
            c.IsExact C ∧ c.AllPrims CompilerGates ∧
            (c.depth : ℝ) ≤ Kc * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) := by sorry

end IntrinsicCutCost
