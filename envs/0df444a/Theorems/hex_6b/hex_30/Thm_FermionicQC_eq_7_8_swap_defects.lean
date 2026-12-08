-- Prove2me | Theorems.hex_6b.hex_30.Thm_FermionicQC_eq_7_8_swap_defects
-- name    : FermionicQC.eq_7_8_swap_defects
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:28.501666+00:00
-- url     : https://prove2.me/theorems/6b3087b9-085c-5340-9090-5ad818516c14
-- title:
--   Sec. 3, Eqs. (7)-(8) (p. 6) — Eqs. (7)-(8): two-LFM gates as qubit circuits with swap defects and vice versa
-- statement:
--   For every parity-preserving two-qubit operator $X$ and LFMs $j<k$ of $m$: $X\{j,k\}=D[k-1,k]\cdots D[j+1,k]\,X[j,k]\,D[j+1,k]\cdots D[k-1,k]$ (7) and $X[j,k]=D\{k-1,k\}\cdots D\{j+1,k\}\,X\{j,k\}\,D\{j+1,k\}\cdots D\{k-1,k\}$ (8), $D=\Lambda(\sigma^z)$. The circuit (7) consists of $2(k-j-1)+1$ gate applications. Moreover (p. 5), for every parity-preserving $p$-qubit operator $Y$ and consecutive LFMs $i,i+1,\dots,i+p-1$ of $m$: $Y\{i,\dots,i+p-1\}=Y[i,\dots,i+p-1]$ (in particular $X\{j\}=X[j]$).
--
--   Differences from the source:
--   - reading: 'any two-LFM operator X{j,k}' / 'any parity-preserving two-qubit operator' → X parity-preserving in both (7) and (8); reason: LFM gates are physical (parity-preserving) operators by the standing assumption of Secs. 2-3; (7) fails for odd X such as X = a_0
--   - encoding: the gate count 2(k−j−1)+1 implicit in (7) → length of the list of factors of (7) equals 2(k−j−1)+1; reason: the count is read off the displayed circuit
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 3, Eqs. (7)-(8) (p. 6)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 3, Eqs. (7)-(8) (p. 6).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 3, Eqs. (7)-(8)** (p. 6). For a parity-preserving two-LFM operator `X` and LFMs `j < k`,
`X{j,k} = D[k-1,k] ⋯ D[j+1,k] X[j,k] D[j+1,k] ⋯ D[k-1,k]` (Eq. (7)) and
`X[j,k] = D{k-1,k} ⋯ D{j+1,k} X{j,k} D{j+1,k} ⋯ D{k-1,k}` (Eq. (8)), with `D = Λ(σ^z)`; the circuit (7) has
`2(k-j-1) + 1` gate applications. Also (p. 5): for consecutive LFMs, `X{j, j+1, …, j+p-1} = X[j, j+1, …, j+p-1]`
for every parity-preserving `p`-qubit `X` (in particular `X{j} = X[j]`). -/
theorem eq_7_8_swap_defects (m : ℕ) (X : Op 2) (hX : IsParityPreserving X) (j k : Fin m) (hjk : j < k) :
    let Ds : List (Op m) :=
      ((List.finRange m).filter (fun l => decide (j < l ∧ l < k))).map (fun l => gate2 cz l k)
    let Fs : List (Op m) :=
      ((List.finRange m).filter (fun l => decide (j < l ∧ l < k))).map (fun l => lfmApply cz ![l, k])
    lfmApply X ![j, k] = Ds.reverse.prod * gate2 X j k * Ds.prod ∧
    gate2 X j k = Fs.reverse.prod * lfmApply X ![j, k] * Fs.prod ∧
    (Ds.reverse ++ [gate2 X j k] ++ Ds).length = 2 * (k.val - j.val - 1) + 1 ∧
    ∀ (p : ℕ) (Y : Op p), IsParityPreserving Y → ∀ (i : ℕ) (hi : i + p ≤ m),
      lfmApply Y (fun r : Fin p => (⟨i + r.val, by have := r.isLt; omega⟩ : Fin m)) =
        qubitApply Y (fun r : Fin p => (⟨i + r.val, by have := r.isLt; omega⟩ : Fin m)) := by sorry

end FermionicQC
