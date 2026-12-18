-- Prove2me | Theorems.hex_77.hex_27.Thm_OptCorrEqEFG_write_nash_sentence
-- name    : OptCorrEqEFG.write_nash_sentence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:54:05.164758+00:00
-- url     : https://prove2.me/theorems/7727e975-e5d5-5d30-afd7-c9960837f1e7
-- title:
--   Polynomial-time encoding of the Nash threshold sentence
-- statement:
--   There is a total polynomial-time map on binary strings which, on the code of a valid extensive-form threshold instance, outputs the code of the finite existential-real sentence for equations (34)–(40). On strings outside the valid instance encoding it returns the empty string.
--
--   $$
--   f(\operatorname{enc}(G,\omega,\lambda))
--    = \operatorname{enc}(\varphi_{G,\omega,\lambda}).
--   $$
--
--   The construction concerns writing the sentence, including its variable indices and signed rational coefficients.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, https://arxiv.org/abs/2507.11509v2, Section 6.1 and Appendix H.1, equations (34)–(40), p. 51.

import Definitions.hex_51.hex_b9.Def_OptCorrEqEFG_NashSentence
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
open OptCorrEqEFG OptCorrEqEFG.NashFormula

theorem OptCorrEqEFG.write_nash_sentence :
    ∃ f : List Bool → List Bool, CookPvsNP.PolyTimeComputable f ∧
      (∀ x : ThrInst, f x.1.encBool = (nashSentence x.1.game.toEFG x.1.omega x.1.thr).encode) ∧
      ∀ w, (¬ ∃ x : ThrInst, x.1.encBool = w) → f w = [] := by sorry
