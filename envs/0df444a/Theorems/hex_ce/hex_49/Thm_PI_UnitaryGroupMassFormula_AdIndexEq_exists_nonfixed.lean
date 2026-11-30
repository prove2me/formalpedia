-- Prove2me | Theorems.hex_ce.hex_49.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_exists_nonfixed
-- name    : PI.UnitaryGroupMassFormula.AdIndexEq.exists_nonfixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:40:10.317035+00:00
-- url     : https://prove2.me/theorems/ce491cfd-7331-4f23-85c8-a657ba2315a8
-- title:
--   Ad Index Eq: exists nonfixed
-- statement:
--   The Ad Index Eq construction uses the exists nonfixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicIndexEquality/InertPowD.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicIndexEquality/InertPowD.lean#L14-L23

import Definitions.hex_32.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_InertPowDefs
import Definitions.hex_55.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_InertQRG
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_44.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Hensel
import Definitions.hex_bf.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_InertPowD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AdIndexEq
open NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open Formalism.MainNotions.S

theorem PI.UnitaryGroupMassFormula.AdIndexEq.exists_nonfixed (I : AutInst) : ∃ θ : I.E, star θ ≠ θ := by sorry
