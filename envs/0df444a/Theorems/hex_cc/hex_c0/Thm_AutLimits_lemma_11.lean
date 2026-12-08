-- Prove2me | Theorems.hex_cc.hex_c0.Thm_AutLimits_lemma_11
-- name    : AutLimits.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:03.716554+00:00
-- url     : https://prove2.me/theorems/ccc078cf-354f-5c0f-9f0b-cd55719b5dc0
-- title:
--   Lemma 11 (p. 68) — Stabilizer of a complete totally isotropic flag and its symplectic overgroups
-- statement:
--   **Lemma 11** (arXiv:2609.19250v1, p. 68). For every k ≥ 1 and complete totally isotropic flag 0 < E1 < … < Ek in the standard symplectic space F2^{2k} (dim Ei = i), U_F = Stab_{Sp(2k,F2)}(F) has order 2^{k²} and is a Sylow 2-subgroup of Sp(2k,F2); and every subgroup K with U_F ≤ K ≤ Sp(2k,F2) equals Stab_{Sp(2k,F2)}(E_{d1} < … < E_{dr}) for some I = {d1 < … < dr} ⊆ [k] (I = ∅ giving Sp(2k,F2)).
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: complete totally isotropic flag 0 < E_1 < ⋯ < E_k, U_F, Stab(E_{d_1} < ⋯ < E_{d_r}) → E : Fin k → subspaces, strictly increasing, dim E i = i + 1, isotropic; U_F = ⨅_i Stab(E i); Stab of a subflag = ⨅_{i ∈ I} Stab(E i); reason: 0-based indexing; the stabilizer of a flag is the intersection of the stabilizers of its members
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Lemma 11, p. 68

import Mathlib
import Definitions.hex_56.hex_3f.Def_AutLimits_Symplectic

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Lemma 11** (stabilizer of a complete totally isotropic flag and its symplectic overgroups;
arXiv:2609.19250v1, p. 68). In `F₂^{2k}` fix a complete totally isotropic flag
`0 < E₁ < E₂ < ⋯ < E_k`, `dim Eᵢ = i` (here `E (i : Fin k)` is `E_{i+1}`), and let
`U_F = Stab_{Sp(2k,F₂)}(F) = {M : M(Eᵢ) = Eᵢ ∀ i}`. Then `|U_F| = 2^{k²}`, so `U_F` is a Sylow
2-subgroup of `Sp(2k, F₂)`; and every `K` with `U_F ≤ K ≤ Sp(2k, F₂)` is
`Stab_{Sp(2k,F₂)}(E_{d₁} < ⋯ < E_{d_r})` for some `I = {d₁ < ⋯ < d_r} ⊆ [k]` (`I = ∅` giving
`Sp(2k, F₂)`). -/
theorem lemma_11 (k : ℕ) (hk : 1 ≤ k) (E : Fin k → Submodule (ZMod 2) (BVec (Fin k)))
    (hE : StrictMono E) (hdim : ∀ i, Module.finrank (ZMod 2) (E i) = i + 1)
    (hiso : ∀ i, IsTotallyIsotropic (E i)) :
    Nat.card ↥(⨅ i, stabSp (E i : Set (BVec (Fin k)))) = 2 ^ (k ^ 2) ∧
    (∃ S : Sylow 2 (Sp (Fin k)), (S : Subgroup (Sp (Fin k))) = ⨅ i, stabSp (E i : Set (BVec (Fin k)))) ∧
    ∀ K : Subgroup (Sp (Fin k)), (⨅ i, stabSp (E i : Set (BVec (Fin k)))) ≤ K →
      ∃ I : Finset (Fin k), K = ⨅ i ∈ I, stabSp (E i : Set (BVec (Fin k))) := by sorry

end AutLimits
