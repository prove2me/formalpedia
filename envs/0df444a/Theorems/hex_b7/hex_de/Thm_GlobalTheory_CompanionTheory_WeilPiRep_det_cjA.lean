-- Prove2me | Theorems.hex_b7.hex_de.Thm_GlobalTheory_CompanionTheory_WeilPiRep_det_cjA
-- name    : GlobalTheory.CompanionTheory.WeilPiRep.det_cjA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:40:12.80065+00:00
-- url     : https://prove2.me/theorems/b7de478b-0da0-55cd-8462-0cfbd95fa766
-- title:
--   Weil Pi Rep: det cj A
-- statement:
--   The Weil Pi Rep construction uses the det cj A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilInducedRepresentationHypothesis.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilInducedRepresentationHypothesis.lean#L28-L30

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul
import Definitions.hex_5b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NsgDivNorm
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_47.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationHypothesisStatement
import Definitions.hex_2d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilPiRep
variable {F : Type} [Field F]

theorem GlobalTheory.CompanionTheory.WeilPiRep.det_cjA {A : F} (hA : A ≠ 0) (M : Matrix (Fin 2) (Fin 2) F) : (cjA A M).det = M.det := by sorry
