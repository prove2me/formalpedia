-- Prove2me | Theorems.hex_c0.hex_8d.Thm_GlobalTheory_HeisDeriv_evI_sum
-- name    : GlobalTheory.HeisDeriv.evI_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:41:41.852855+00:00
-- url     : https://prove2.me/theorems/c08d54a3-4b9e-5633-b06e-98f15351d0f5
-- title:
--   Heis Deriv: ev I sum
-- statement:
--   The Heis Deriv construction uses the ev I sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsArchSchwartzDerivativeHeisenbergLine.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsArchSchwartzDerivativeHeisenbergLine.lean#L20-L24

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchSchwartzDerivativeHeisenbergLine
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

theorem GlobalTheory.HeisDeriv.evI_sum {κ : Type} [Fintype κ] (g : κ → AF F) : evI F (∑ i, g i) = ∑ i, evI F (g i) := by sorry
