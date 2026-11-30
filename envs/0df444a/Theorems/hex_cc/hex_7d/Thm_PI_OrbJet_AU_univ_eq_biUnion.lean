-- Prove2me | Theorems.hex_cc.hex_7d.Thm_PI_OrbJet_AU_univ_eq_biUnion
-- name    : PI.OrbJet.AU.univ_eq_biUnion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:47:33.718433+00:00
-- url     : https://prove2.me/theorems/cc7de2bc-8521-5cae-999a-2ecf43ec70b7
-- title:
--   AU: univ eq bi Union
-- statement:
--   The AU construction uses the univ eq bi Union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/UnivEqBiUnion.lean#L13-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/UnivEqBiUnion.lean#L13-L38

import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
import Definitions.hex_6a.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_UnivEqBiUnion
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
open Formalism.BasicNotions Formalism.MainNotions.G PI.OrbJet PI.OrbJet.OrbW PI.OrbShared PI.OrbJet.OJ
variable (D : D7) (p : ℕ) [Fact p.Prime]

theorem PI.OrbJet.AU.univ_eq_biUnion {R : Finset (Pl D)} (hR : IsReps D p R) :
    (Finset.univ : Finset (Pl D)) = R.biUnion (fun r => Finset.univ.image (orbMap D p r)) := by sorry
