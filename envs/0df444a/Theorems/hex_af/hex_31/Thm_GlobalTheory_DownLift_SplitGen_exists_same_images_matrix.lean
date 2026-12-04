-- Prove2me | Theorems.hex_af.hex_31.Thm_GlobalTheory_DownLift_SplitGen_exists_same_images_matrix
-- name    : GlobalTheory.DownLift.SplitGen.exists_same_images_matrix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:54:26.087323+00:00
-- url     : https://prove2.me/theorems/af310cb6-673c-59da-a87e-4c7a6d8396b8
-- title:
--   Split Gen: exists same images matrix
-- statement:
--   The Split Gen construction uses the exists same images matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSameImagesMatrix.lean#L96-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSameImagesMatrix.lean#L96-L277

import Mathlib
import Definitions.hex_dc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantSchwartzMemSpanLatticeIndicators
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSameImagesMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitGen
variable (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)]
  [Field K] [Algebra O K] [IsFractionRing O K] (n r : ℕ)
variable {O K n r}
variable (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] (n r : ℕ)
variable {O K n r}

theorem GlobalTheory.DownLift.SplitGen.exists_same_images_matrix (hr : r ≤ n) {d : O} (hd : d ≠ 0) {V I : Type}
    [AddCommGroup V] [Module ℂ V]
    (M : I → V →ₗ[ℂ] (Matrix (Fin n) (Fin r) K → ℂ)) (f : V) (G : Submodule ℂ V)
    (hP : ∀ i, M i f ∈ _root_.GlobalTheory.DownLift.SplitGen.invFun O K n r d)
    (hG : ∀ z (g : GL (Fin r) K), ∃ F ∈ G, ∀ i, M i F = M i f z • Set.indicator
      {x : Matrix (Fin n) (Fin r) K | ∃ z : Matrix (Fin n) (Fin r) O, x * (g : Matrix _ _ K) = z.map (algebraMap O K)}
      (fun _ => (1 : ℂ))) :
    ∃ F ∈ G, ∀ i, M i F = M i f := by sorry
