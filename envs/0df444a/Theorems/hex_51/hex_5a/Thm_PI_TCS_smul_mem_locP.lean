-- Prove2me | Theorems.hex_51.hex_5a.Thm_PI_TCS_smul_mem_locP
-- name    : PI.TCS.smul_mem_locP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:29:08.878563+00:00
-- url     : https://prove2.me/theorems/515a3c03-9859-5628-94b3-fe95cb0e2a2b
-- title:
--   TCS: smul mem loc P
-- statement:
--   The TCS construction uses the smul mem loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L93-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L93-L103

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

theorem PI.TCS.smul_mem_locP {p : Ideal (𝓞 E)} [hp : p.IsPrime] {L : Submodule (𝓞 E) S.V} {c : E} {v : S.V}
    (hc : c ∈ locInt p) (hv : v ∈ Formalism.HermitianLatticesTheory.localization₂ p L) : c • v ∈ Formalism.HermitianLatticesTheory.localization₂ p L := by sorry
