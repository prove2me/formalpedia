-- Prove2me | Theorems.hex_72.hex_2d.Thm_P2M_GlobalTheory_appTop_algebra_OfHom_f12e8b287be4
-- name    : P2M_GlobalTheory_appTop_algebra_OfHom_f12e8b287be4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:37:26.478657+00:00
-- url     : https://prove2.me/theorems/722dc1e5-bc41-5020-a82f-a768f8f1b590
-- title:
--   P2 M Global Theory app Top algebra Of Hom f12e8b287be4: P2 M Global Theory app Top algebra Of Hom f12e8b287be4
-- statement:
--   The P2 M Global Theory app Top algebra Of Hom f12e8b287be4 construction uses the P2 M Global Theory app Top algebra Of Hom f12e8b287be4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/HigherDirectImagesVanishOfIsAffineHom.lean#L259-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/HigherDirectImagesVanishOfIsAffineHom.lean#L259-L265

import Mathlib
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfAcyclic
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfSheafPullback
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X Y : Scheme.{u}} {g : Y ⟶ X}

theorem P2M_GlobalTheory_appTop_algebra_OfHom_f12e8b287be4 {R : Type u} [CommRing R] (g : Y ⟶ X) (p : X ⟶ Spec (.of R))
    {q : Y ⟶ Spec (.of R)} (w : g ≫ p = q) (r : R) :
    letI := algebraΓOfHom p
    letI := algebraΓOfHom q
    g.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) r := by sorry

alias «GlobalTheory».«appTop_algebraΓOfHom» := P2M_GlobalTheory_appTop_algebra_OfHom_f12e8b287be4
