-- Prove2me | Theorems.hex_ac.hex_f8.Thm_PI_TCS_mul_mem_locInt
-- name    : PI.TCS.mul_mem_locInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:50:01.107821+00:00
-- url     : https://prove2.me/theorems/acf85924-8f8b-568e-8edf-92d03ea64e8e
-- title:
--   TCS: mul mem loc Int
-- statement:
--   The TCS construction uses the mul mem loc Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L172-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L172-L176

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

theorem PI.TCS.mul_mem_locInt {p : Ideal (𝓞 E)} [p.IsPrime] {n : ℕ} {A B : Matrix (Fin n) (Fin n) E}
    (hA : ∀ a b, A a b ∈ locInt p) (hB : ∀ a b, B a b ∈ locInt p) : ∀ a b, (A * B) a b ∈ locInt p := by sorry
