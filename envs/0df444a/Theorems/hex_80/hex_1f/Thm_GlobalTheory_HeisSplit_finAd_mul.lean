-- Prove2me | Theorems.hex_80.hex_1f.Thm_GlobalTheory_HeisSplit_finAd_mul
-- name    : GlobalTheory.HeisSplit.finAd_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:44:22.182309+00:00
-- url     : https://prove2.me/theorems/801fd802-0d7c-5efb-976e-f3f239024917
-- title:
--   Heis Split: fin Ad mul
-- statement:
--   The Heis Split construction uses the fin Ad mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergRhoSplitArchimedeanFinite.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergRhoSplitArchimedeanFinite.lean#L29-L33

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ec.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergRhoSplitArchimedeanFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.HeisSplit
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.HeisSplit.finAd_mul (x : AF F) : finAd F x.2 * finAd F 1 = x * finAd F 1 := by sorry
