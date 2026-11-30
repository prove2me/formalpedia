-- Prove2me | Theorems.hex_ab.hex_67.Thm_UpperTheory_Reformulated_B_Uc15_exists_nsmul_mem
-- name    : UpperTheory.Reformulated.B.Uc15.exists_nsmul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:55.680471+00:00
-- url     : https://prove2.me/theorems/ab678827-af18-5327-85c9-3c51374670de
-- title:
--   Uc15: exists nsmul mem
-- statement:
--   The Uc15 construction uses the exists nsmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsNsmulIntegral.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsNsmulIntegral.lean#L17-L45

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3c.hex_c6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsNsmulIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Uc15.exists_nsmul_mem :
    ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E] [inst_2 : NumberField.IsCMField E] {r : ℕ}
      (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r) (u : Fin r → E), ∃ (N : ℕ), N ≠ (0 : ℕ) ∧ N • u ∈ X.Λ := by sorry
