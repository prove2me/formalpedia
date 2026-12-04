-- Prove2me | Theorems.hex_94.hex_c6.Thm_GlobalTheory_RealLift_sgnAd_mul_self
-- name    : GlobalTheory.RealLift.sgnAd_mul_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:37:21.859586+00:00
-- url     : https://prove2.me/theorems/94c650c4-f533-53ae-9186-d2aa73b1ff9a
-- title:
--   Real Lift: sgn Ad mul self
-- statement:
--   The Real Lift construction uses the sgn Ad mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AtAlgebraMapSgnAdSubOne.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AtAlgebraMapSgnAdSubOne.lean#L18-L21

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtAlgebraMapSgnAdSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.RealLift
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Classical
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.RealLift.sgnAd_mul_self (w : InfinitePlace F) : sgnAd w * sgnAd w = 1 := by sorry
