-- Prove2me | Theorems.hex_cb.hex_f9.Thm_GlobalTheory_CompanionTheory_JLiftDP_prod_expS_eq_one
-- name    : GlobalTheory.CompanionTheory.JLiftDP.prod_expS_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:28:52.335834+00:00
-- url     : https://prove2.me/theorems/cbf9412d-cbf8-5533-9b3d-51afff9575a5
-- title:
--   JLift DP: prod exp S eq one
-- statement:
--   The JLift DP construction uses the prod exp S eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDpOfCompOnGens.lean#L263-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDpOfCompOnGens.lean#L263-L288

import Mathlib
import Definitions.hex_b4.hex_7a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIdealLifts_NilpotentDividedPowerTrivial
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Definitions.hex_a9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowerEvalTwoVarsRingHom
import Definitions.hex_14.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PositivityTheory.JLift
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JLiftDP
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {I : Ideal R} (κ : DividedPowers I)

theorem GlobalTheory.CompanionTheory.JLiftDP.prod_expS_eq_one [Module.Flat R A] (c : I →₀ A)
    (hc : (c.sum fun i a ↦ a * algebraMap R A i) = 0) :
    (c.prod fun i a ↦ PowerSeries.mk fun n ↦ a ^ n * algebraMap R A (κ.dpow n i)) = 1 := by sorry
