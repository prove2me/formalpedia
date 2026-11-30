-- Prove2me | Theorems.hex_d0.hex_5f.Thm_PI_TCS_coe_mem_locInt
-- name    : PI.TCS.coe_mem_locInt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:55:00.987706+00:00
-- url     : https://prove2.me/theorems/d05fe710-c1db-551c-89ff-1cd12087946f
-- title:
--   TCS: coe mem loc Int
-- statement:
--   The TCS construction uses the coe mem loc Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L43-L44

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.TCS.coe_mem_locInt (p : Ideal (𝓞 E)) [p.IsPrime] (a : 𝓞 E) : (a : E) ∈ locInt p := by sorry
