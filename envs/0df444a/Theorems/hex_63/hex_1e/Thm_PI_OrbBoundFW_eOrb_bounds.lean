-- Prove2me | Theorems.hex_63.hex_1e.Thm_PI_OrbBoundFW_eOrb_bounds
-- name    : PI.OrbBoundFW.eOrb_bounds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:24:18.375239+00:00
-- url     : https://prove2.me/theorems/631e3c70-51f9-5912-a4de-edc723639cbb
-- title:
--   Orb Bound FW: e Orb bounds
-- statement:
--   The Orb Bound FW construction uses the e Orb bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/HidaSetting.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/HidaSetting.lean#L59-L65

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_9b.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_HidaSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}

theorem PI.OrbBoundFW.eOrb_bounds {X : Inst D L} {E : Ent D} (hS : Shape D L X E) (p : ℕ) (u : D.what₂.Word) {i : ℕ}
    (hi : i < D.R.m) (z : Pl D) (s : ZMod (nP D p)) :
    0 ≤ eOrb E p u i z s ∧ eOrb E p u i z s ≤ 4 * wOrb D p i z s := by sorry
