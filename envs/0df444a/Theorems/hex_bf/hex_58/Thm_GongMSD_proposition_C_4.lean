-- Prove2me | Theorems.hex_bf.hex_58.Thm_GongMSD_proposition_C_4
-- name    : GongMSD.proposition_C_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:11.835695+00:00
-- url     : https://prove2.me/theorems/bf585d5f-3f70-5fc2-8e3f-644aa2ea0551
-- title:
--   Proposition C.4 — the $m$-qudit circuit with injected $U_7^\beta[g_i]$ realizes the distillation protocol of $G$
-- statement:
--   Let $G\in\mathbb F_q^{m\times n}$ ($q=2^s$) be an X-generator matrix with $k$ logical qudits, $E|u\rangle=|\sum_au_ag_a\rangle$, and model each faulty twirled $U_7^\beta[g_i]$ as $U_7^\beta[g_i]$ followed by an arbitrary Z-type error $Z^{e_i}[g_i]$. For every $\beta$ and every error pattern $e\in\mathbb F_q^n$: (1) $E\cdot\prod_i(Z^{e_i}[g_i]U_7^\beta[g_i])=(\bigotimes_iZ^{e_i}U_7^\beta)\cdot E$; (2) $E|+\rangle^{\otimes m}$ is the encoded $|+\rangle^{\otimes k}$, $\sum_{u\in\mathbb F_q^k}|\bar u\rangle$; (3) for every stabilizer row $a>k$, $E^\dagger X(g_a)E=X(e_a)$, so measuring qudit $a$ in the X basis measures the X stabilizer $X(g_a)$. Hence the measurement results are the X-stabilizer syndromes and qudits $1,\dots,k$ carry the output of the traditional protocol.
--
--   Differences from the source:
--   - reading: "faulty twirled $U_7^\beta[g_i]$ gates" → $U_7^\beta[g_i]$ followed by an arbitrary Z-type error $Z^{e_i}[g_i]$, for every error pattern; reason: twirling leaves only Z errors (footnote 51, Prop. 3.3); the proof's identities hold for every pattern
--   - reading: "qudits 1 through k contain the final distilled $(U_7^\beta|+\rangle)^{\otimes k}$" → the circuit identities (1)-(3); reason: these are the proof's Eqs. (172), (179)-(185)
--   - encoding: $|+\rangle^{\otimes m}$, $|\bar u\rangle$ → unnormalized; reason: normalization is a common positive factor
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Proposition C.4, p. 75

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Proposition C.4** (arXiv:2608.09727v1, pp. 75-76). Let `G ∈ F_q^{m×n}` (`q = 2^s`) be an
X-generator matrix with `k` logical qudits, `E|u⟩ = |Σ_a u_a g_a⟩`, and model the faulty twirled
`U_7^β[g_i]` as `U_7^β[g_i]` followed by an arbitrary `Z`-type error `Z^{e_i}[g_i]`. Then for every
`β` and every error pattern `e`: (1) `E · Π_i (Z^{e_i}[g_i] U_7^β[g_i]) = (⊗_i Z^{e_i} U_7^β) · E`, so
the `m`-qudit circuit on `|+⟩^{⊗m}` produces, under `E`, the state of the traditional protocol on the
encoded `|+⟩^{⊗k}` (which `E|+⟩^{⊗m}` is: `Σ_{u ∈ F^k} |ū⟩`); (2) for every stabilizer row
`a ≥ k`, `E† X(g_a) E = X(e_a)`, so measuring qudit `a` in the `X` basis measures the X stabilizer
`X(g_a)`; consequently qudits `1,…,k` carry the output of the traditional protocol. -/
theorem proposition_C_4 (s : ℕ) {m n : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ)
    (hG : IsXGenerator G k) (β : BinField s) (e : Fin n → BinField s) :
    let col : Fin n → Fin m → BinField s := fun i a => G a i
    encodeIso G * (List.ofFn fun i => zCol (e i) (col i) * u7Col β (col i)).prod =
        transversalDiag (fun i γ => sgn (tr (e i * γ)) * sgn (tr (β * γ ^ 7))) * encodeIso G ∧
      encodeIso G *ᵥ (fun _ => (1 : ℂ)) =
        (∑ u : Fin m → BinField s, if (∀ a : Fin m, k ≤ a.val → u a = 0) then codeState G k u else 0) ∧
      ∀ a : Fin m, k ≤ a.val →
        (encodeIso G)ᴴ * quditX (G a) * encodeIso G = quditX (Pi.single a 1) := by sorry

end GongMSD
