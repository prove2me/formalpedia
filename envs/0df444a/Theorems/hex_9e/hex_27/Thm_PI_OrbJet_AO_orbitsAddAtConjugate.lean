-- Prove2me | Theorems.hex_9e.hex_27.Thm_PI_OrbJet_AO_orbitsAddAtConjugate
-- name    : PI.OrbJet.AO.orbitsAddAtConjugate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:46:54.766413+00:00
-- url     : https://prove2.me/theorems/9e2771de-d502-5884-801a-20b1dfd6926a
-- title:
--   AO: orbits Add At Conjugate
-- statement:
--   The AO construction uses the orbits Add At Conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/OrbitsAddAtConjugate.lean#L55-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/OrbitsAddAtConjugate.lean#L55-L156

import Definitions.hex_2c.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ProdRenameExpJetSeries
import Definitions.hex_d0.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_OrbitsAddAtConjugate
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
open PI PI.OrbJet PI.OrbJet.AO
open MvPowerSeries Formalism.BasicNotions Formalism.MainNotions.G PI.OrbJet.OJ
variable {p : ℕ} [Fact p.Prime]

theorem PI.OrbJet.AO.orbitsAddAtConjugate (D : D7) (E : Ent D) : OrbitsAddAtConjugate E := by sorry
