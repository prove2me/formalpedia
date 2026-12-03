-- Prove2me | Theorems.hex_ad.hex_7a.Thm_P2M_UpperTheory_Reformulated_B_Qi53_zA_smul__163f2fd1b40f
-- name    : P2M_UpperTheory_Reformulated_B_Qi53_zA_smul__163f2fd1b40f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:46:20.857985+00:00
-- url     : https://prove2.me/theorems/ad7aaf02-d92d-575d-81de-e9115fdc87ce
-- title:
--   P2 M Upper Theory Reformulated B Qi53 z A smul  163f2fd1b40f: P2 M Upper Theory Reformulated B Qi53 z A smul  163f2fd1b40f
-- statement:
--   The P2 M Upper Theory Reformulated B Qi53 z A smul  163f2fd1b40f construction uses the P2 M Upper Theory Reformulated B Qi53 z A smul  163f2fd1b40f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ZASmul.lean#L21-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ZASmul.lean#L21-L38

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow
import Definitions.hex_02.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ZASmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qi53_zA_smul__163f2fd1b40f.{u_1} :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] {N : Type u_1} [inst_1 : AddCommGroup N]
      [inst_2 : _root_.Module (UpperTheory.Reformulated.B.Qi53.Acris l) N] (n : ℕ),
      (∀ (y : N), (↑l : UpperTheory.Reformulated.B.Qi53.Acris l) ^ n • y = (0 : N)) →
        ∀ (z : ℤ_[l]) (y : N),
          (UpperTheory.Reformulated.B.Qi53.zA l : ℤ_[l] → UpperTheory.Reformulated.B.Qi53.Acris l) z • y =
            ((PadicInt.toZModPow n : ℤ_[l] → ZMod (l ^ n)) z).val • y := by sorry

alias «UpperTheory».«Reformulated».«B».«Qi53».«zA_smul».«» := P2M_UpperTheory_Reformulated_B_Qi53_zA_smul__163f2fd1b40f
