-- Prove2me | Theorems.hex_93.hex_fc.Thm_PI_TCS_mem_gsmul
-- name    : PI.TCS.mem_gsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:50:01.358021+00:00
-- url     : https://prove2.me/theorems/93fcd3a6-3422-5d06-9882-4913bb24558a
-- title:
--   TCS: mem gsmul
-- statement:
--   The TCS construction uses the mem gsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L113-L115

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

theorem PI.TCS.mem_gsmul {G : 𝓞 E} {Λ : Submodule (𝓞 E) S.V} {v : S.V} :
    v ∈ Ideal.span {G} • Λ ↔ ∃ w ∈ Λ, G • w = v := by sorry
