-- Prove2me | Theorems.hex_4f.hex_a1.Thm_P2M_GlobalTheory_CompanionTheory_Hodge_DimShift_h0__lift_ae7dd082de0b
-- name    : P2M_GlobalTheory_CompanionTheory_Hodge_DimShift_h0__lift_ae7dd082de0b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:26.624847+00:00
-- url     : https://prove2.me/theorems/4fa109f0-a06c-5de4-948b-efa1b9de7cf5
-- title:
--   P2 M Global Theory Companion Theory Hodge Dim Shift h0  lift ae7dd082de0b: P2 M Global Theory Companion Theory Hodge Dim Shift h0  lift ae7dd082de0b
-- statement:
--   The P2 M Global Theory Companion Theory Hodge Dim Shift h0  lift ae7dd082de0b construction uses the P2 M Global Theory Companion Theory Hodge Dim Shift h0  lift ae7dd082de0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NaturalDegreeZeroHomologyIso.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NaturalDegreeZeroHomologyIso.lean#L25-L29

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_72.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NaturalDegreeZeroHomologyIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.DimShift
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_CompanionTheory_Hodge_DimShift_h0__lift_ae7dd082de0b (K : CochainComplex (ModuleCat.{0} R) ℕ) {A : ModuleCat.{0} R} (f : A ⟶ K.X 0)
    (hf : f ≫ K.d 0 1 = 0) : ∃ g : A ⟶ K.homology 0, g ≫ h0ι K = f := by sorry

alias «GlobalTheory».«CompanionTheory».«Hodge».«DimShift».«h0ι_lift» := P2M_GlobalTheory_CompanionTheory_Hodge_DimShift_h0__lift_ae7dd082de0b
