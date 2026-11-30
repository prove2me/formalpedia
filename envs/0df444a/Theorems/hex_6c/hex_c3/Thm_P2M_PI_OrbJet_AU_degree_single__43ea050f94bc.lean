-- Prove2me | Theorems.hex_6c.hex_c3.Thm_P2M_PI_OrbJet_AU_degree_single__43ea050f94bc
-- name    : P2M_PI_OrbJet_AU_degree_single__43ea050f94bc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:23:39.665386+00:00
-- url     : https://prove2.me/theorems/6cc3aa64-4bc8-426f-8c78-8e3e4ff7807e
-- title:
--   P2 M PI Orb Jet AU degree single  43ea050f94bc: P2 M PI Orb Jet AU degree single  43ea050f94bc
-- statement:
--   The P2 M PI Orb Jet AU degree single  43ea050f94bc construction uses the P2 M PI Orb Jet AU degree single  43ea050f94bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/JetTdegEqDegree.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/JetTdegEqDegree.lean#L29-L35

import Definitions.hex_6c.hex_2d.Def_Formalism_PeriodIntegrals_OrbAddUp
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Definitions.hex_13.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_SolvableEquivalenceOfBaseChange
import Definitions.hex_df.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_ExpSum
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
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

theorem P2M_PI_OrbJet_AU_degree_single__43ea050f94bc {σ : Type*} (v : σ) (k : ℕ) : (Finsupp.single v k).degree = k := by sorry

alias «PI».«OrbJet».«AU».«degree_single'» := P2M_PI_OrbJet_AU_degree_single__43ea050f94bc
