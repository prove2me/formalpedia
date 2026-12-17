-- Prove2me | Theorems.hex_af.hex_04.Thm_GlobalTheory_GalTwist_modN_trans
-- name    : GlobalTheory.GalTwist.modN_trans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:47:34.907816+00:00
-- url     : https://prove2.me/theorems/af044829-49b5-5b81-a19f-19cec1419c2a
-- title:
--   Gal Twist: mod N trans
-- statement:
--   The Gal Twist construction uses the mod N trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisTwistCompatibleModel.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisTwistCompatibleModel.lean#L42-L43

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_19.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleLevelMapsStatement
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_03.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsTransitionUnique
import Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaInvolutionRealPlacePairs
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisTwistCompatibleModel
import Theorems.hex_cd.hex_ff.Thm_GlobalTheory_SimLift_modN_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GalTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}

theorem GlobalTheory.GalTwist.modN_trans {n : ℕ} {a b c : D.La} (h₁ : D.ModN n (a - b)) (h₂ : D.ModN n (b - c)) : D.ModN n (a - c) := by sorry
