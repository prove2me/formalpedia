-- Prove2me | Theorems.hex_ca.hex_5e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SimplePoleTwistedLift_twist_liftFam
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift.twist_liftFam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:07:29.748069+00:00
-- url     : https://prove2.me/theorems/ca5ef873-1aa4-5e0b-bc7b-06ca772d1833
-- title:
--   Simple Pole Twisted Lift: twist lift Fam
-- statement:
--   The Simple Pole Twisted Lift construction uses the twist lift Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SimplePoleTwistedLift.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SimplePoleTwistedLift.lean#L80-L82

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
open scoped TensorProduct Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift.twist_liftFam (c : Fam E) (m x : HeightOneSpectrum (𝓞 E) → ℂˣ) (t : ℕ) :
    twist (liftFam c m x t) x⁻¹ = twist c m⁻¹ + segFam 1 t := by sorry
