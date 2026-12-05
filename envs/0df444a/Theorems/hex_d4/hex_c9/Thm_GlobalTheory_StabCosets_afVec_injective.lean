-- Prove2me | Theorems.hex_d4.hex_c9.Thm_GlobalTheory_StabCosets_afVec_injective
-- name    : GlobalTheory.StabCosets.afVec_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:19:10.785946+00:00
-- url     : https://prove2.me/theorems/d4c9a898-ceb4-5bd5-8a39-c6519c0a5bfa
-- title:
--   Stab Cosets: af Vec injective
-- statement:
--   The Stab Cosets construction uses the af Vec injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeGaussianSumOfLengthEqTsumStabilizerCosets.lean#L93-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeGaussianSumOfLengthEqTsumStabilizerCosets.lean#L93-L120

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_6c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEqStatement
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
open GlobalTheory GlobalTheory.StabCosets
open GlobalTheory.RatDiscrete IsDedekindDomain
variable (I : AutInst)

theorem GlobalTheory.StabCosets.afVec_injective {m : ℕ} : Function.Injective (afVec I (m := m)) := by sorry
