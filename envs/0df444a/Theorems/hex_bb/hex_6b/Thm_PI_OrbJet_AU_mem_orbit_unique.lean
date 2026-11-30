-- Prove2me | Theorems.hex_bb.hex_6b.Thm_PI_OrbJet_AU_mem_orbit_unique
-- name    : PI.OrbJet.AU.mem_orbit_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:47:27.472651+00:00
-- url     : https://prove2.me/theorems/bb6b1c33-7740-53da-9b3d-b098a76fc7e0
-- title:
--   AU: mem orbit unique
-- statement:
--   The AU construction uses the mem orbit unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ProdMonomialOne.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ProdMonomialOne.lean#L131-L136

import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbJet.OrbW PI.OrbShared
variable (D : D7) (p : ℕ) [Fact p.Prime]

theorem PI.OrbJet.AU.mem_orbit_unique {R : Finset (Pl D)} (hR : IsReps D p R) {r r' : Pl D} (hr : r ∈ R) (hr' : r' ∈ R)
    (s s' : ZMod (nP D p)) (h : orbMap D p r s = orbMap D p r' s') : r = r' := by sorry
