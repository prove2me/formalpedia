-- Prove2me | Theorems.hex_7b.hex_e6.Thm_P2M_GlobalTheory_CompanionTheory_WhittakerTrans_mp_mul__4a60c60a1294
-- name    : P2M_GlobalTheory_CompanionTheory_WhittakerTrans_mp_mul__4a60c60a1294
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:11.593645+00:00
-- url     : https://prove2.me/theorems/7be68026-93f0-58e4-be2f-dc208da3bb49
-- title:
--   P2 M Global Theory Companion Theory Whittaker Trans mp mul  4a60c60a1294: P2 M Global Theory Companion Theory Whittaker Trans mp mul  4a60c60a1294
-- statement:
--   The P2 M Global Theory Companion Theory Whittaker Trans mp mul  4a60c60a1294 construction uses the P2 M Global Theory Companion Theory Whittaker Trans mp mul  4a60c60a1294 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerRightTranslation.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerRightTranslation.lean#L13-L15

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerTrans
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem P2M_GlobalTheory_CompanionTheory_WhittakerTrans_mp_mul__4a60c60a1294 (x y : Fˣ) (s : ℂ) : mp (x * y) s = mp x s * mp y s := by sorry

alias «GlobalTheory».«CompanionTheory».«WhittakerTrans».«mp_mul'» := P2M_GlobalTheory_CompanionTheory_WhittakerTrans_mp_mul__4a60c60a1294
