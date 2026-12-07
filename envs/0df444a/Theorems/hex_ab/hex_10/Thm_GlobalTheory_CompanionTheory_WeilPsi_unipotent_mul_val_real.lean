-- Prove2me | Theorems.hex_ab.hex_10.Thm_GlobalTheory_CompanionTheory_WeilPsi_unipotent_mul_val_real
-- name    : GlobalTheory.CompanionTheory.WeilPsi.unipotent_mul_val_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:23.085399+00:00
-- url     : https://prove2.me/theorems/ab10edbc-3a30-5e61-a9f4-0274ccb3b161
-- title:
--   Weil Psi: unipotent mul val real
-- statement:
--   The Weil Psi construction uses the unipotent mul val real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilAdditiveCharacterHypothesis.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilAdditiveCharacterHypothesis.lean#L22-L26

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_1c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilAdditiveCharacterHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilPsi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem GlobalTheory.CompanionTheory.WeilPsi.unipotent_mul_val_real (x : F) (g : GL (Fin 2) F) :
    (uni2 x * g).val =
      !![g.val 0 0 + x * g.val 1 0, g.val 0 1 + x * g.val 1 1; g.val 1 0, g.val 1 1] := by sorry
