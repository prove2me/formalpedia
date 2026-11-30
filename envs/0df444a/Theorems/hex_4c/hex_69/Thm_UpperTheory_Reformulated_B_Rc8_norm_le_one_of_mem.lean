-- Prove2me | Theorems.hex_4c.hex_69.Thm_UpperTheory_Reformulated_B_Rc8_norm_le_one_of_mem
-- name    : UpperTheory.Reformulated.B.Rc8.norm_le_one_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:11.082482+00:00
-- url     : https://prove2.me/theorems/4c69bb53-8b08-5635-9912-ba1b20d4b753
-- title:
--   Rc8: norm le one of mem
-- statement:
--   The Rc8 construction uses the norm le one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsFurtherTail.lean#L5-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsFurtherTail.lean#L5-L21

import Mathlib
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_ef.hex_0c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Rc8.norm_le_one_of_mem :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] (c : UpperTheory.V.HV.Coef l)
    {x : Formalism.ConjugateSelfDual.Qbar l},
    x ∈ c.O →
      ‖x‖ ≤
        (1 :
          ℝ) := by sorry
