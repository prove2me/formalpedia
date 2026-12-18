-- Prove2me | Theorems.hex_72.hex_cc.Thm_GlobalTheory_BplusDescent_exists_split_of_finite_projective
-- name    : GlobalTheory.BplusDescent.exists_split_of_finite_projective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:30:49.86392+00:00
-- url     : https://prove2.me/theorems/72cc99c8-d647-5e31-a36a-7f8d9426cc6b
-- title:
--   Bplus Descent: exists split of finite projective
-- statement:
--   The Bplus Descent construction uses the exists split of finite projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplittingOfLattice.lean#L13-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplittingOfLattice.lean#L13-L50

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsTop
import Definitions.hex_5c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplittingOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent
open GlobalTheory GlobalTheory.BplusDescent

theorem GlobalTheory.BplusDescent.exists_split_of_finite_projective {R K : Type*} [CommRing R] [Field K] (f : R →+* K) (h : ℕ)
    (L : Submodule R (Fin h → R)) (c : R) (hc : f c ≠ 0) [Module.Finite R L] [Module.Projective R L]
    (hL : ∀ x : Fin h → R, c • x ∈ L) :
    ∃ (n : ℕ) (g : Fin n → Fin h → R) (S : Fin n → Fin h → K), (∀ k, g k ∈ L) ∧
      (∀ i i' : Fin h, ∑ k, f (g k i) * S k i' = if i = i' then 1 else 0) ∧
      ∀ v ∈ L, ∀ k, ∃ r : R, f r = ∑ i, S k i * f (v i) := by sorry
