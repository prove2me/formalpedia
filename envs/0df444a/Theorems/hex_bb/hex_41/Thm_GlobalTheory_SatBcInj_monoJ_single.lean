-- Prove2me | Theorems.hex_bb.hex_41.Thm_GlobalTheory_SatBcInj_monoJ_single
-- name    : GlobalTheory.SatBcInj.monoJ_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:49:34.191437+00:00
-- url     : https://prove2.me/theorems/bb4144eb-b7cb-5be5-8e88-dd815061fddd
-- title:
--   Sat Bc Inj: mono J single
-- statement:
--   The Sat Bc Inj construction uses the mono J single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedBaseChangeEqOfSatakeEq.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedBaseChangeEqOfSatakeEq.lean#L86-L89

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEq
import Theorems.hex_46.hex_0e.Thm_GlobalTheory_LGrp_bcParam_of_weylConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatBcInj
open Formalism.UG GlobalTheory.InertThetaCompare GlobalTheory.LFun.Orbit Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting (labInd)
open GlobalTheory.LGrp (WeylConjU bcParam bcParam_of_weylConj)
variable {m : ℕ}

theorem GlobalTheory.SatBcInj.monoJ_single (i₀ : Fin m) (k : ℕ) (δ : Fin m → ℂ) : monoJ (Pi.single i₀ (k : ℤ)) δ = δ i₀ ^ k := by sorry
