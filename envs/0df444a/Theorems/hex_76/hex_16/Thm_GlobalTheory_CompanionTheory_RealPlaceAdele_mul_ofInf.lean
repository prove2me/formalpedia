-- Prove2me | Theorems.hex_76.hex_16.Thm_GlobalTheory_CompanionTheory_RealPlaceAdele_mul_ofInf
-- name    : GlobalTheory.CompanionTheory.RealPlaceAdele.mul_ofInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:08:13.565776+00:00
-- url     : https://prove2.me/theorems/7616d85e-3594-5a9c-ab62-72ef6a78e808
-- title:
--   Real Place Adele: mul of Inf
-- statement:
--   The Real Place Adele construction uses the mul of Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/ExistsAdelePiInf.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/ExistsAdelePiInf.lean#L16-L22

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_9e.hex_87.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExistsAdelePiInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealPlaceAdele
open scoped TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.RealPlaceAdele.mul_ofInf (u : AF F) (hu : evI F u = 0) (c : ∀ w : InfinitePlace F, w.Completion) : u * ofInf c = 0 := by sorry
