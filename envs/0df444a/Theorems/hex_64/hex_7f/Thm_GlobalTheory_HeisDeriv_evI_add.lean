-- Prove2me | Theorems.hex_64.hex_7f.Thm_GlobalTheory_HeisDeriv_evI_add
-- name    : GlobalTheory.HeisDeriv.evI_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:43:30.26258+00:00
-- url     : https://prove2.me/theorems/647fc440-9b05-50b1-9053-650e321ed908
-- title:
--   Heis Deriv: ev I add
-- statement:
--   The Heis Deriv construction uses the ev I add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsArchSchwartzDerivativeHeisenbergLine.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsArchSchwartzDerivativeHeisenbergLine.lean#L14-L15

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchSchwartzDerivativeHeisenbergLine
import Theorems.hex_3a.hex_34.Thm_Formalism_L2_Pj_evI_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.HeisDeriv
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HeisDeriv.evI_add (a b : AF F) : evI F (a + b) = evI F a + evI F b := by sorry
