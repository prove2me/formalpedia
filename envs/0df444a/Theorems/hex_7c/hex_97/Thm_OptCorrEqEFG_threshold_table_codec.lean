-- Prove2me | Theorems.hex_7c.hex_97.Thm_OptCorrEqEFG_threshold_table_codec
-- name    : OptCorrEqEFG.threshold_table_codec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:40:33.1775+00:00
-- url     : https://prove2.me/theorems/7c975503-3328-5bbe-a149-047471d7980c
-- title:
--   Reading and writing extensive-form game tables in polynomial time
-- statement:
--   A total polynomial-time reader and writer translate between the binary threshold encoding and the working tables. For every valid instance $x$ and every working table $d$,
--   $$
--   R(\operatorname{enc}(x))=\operatorname{repr}(x),\qquad
--   W(d)=\operatorname{enc}(\operatorname{asThreshold}(d)).
--   $$
--   The decoder is required to recover all valid inputs. Re-encoding permits a separate canonicality check on arbitrary strings.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, https://arxiv.org/abs/2507.11509v2, Section 2, Appendix A.1, and Appendix H.1, equations (34)–(40). The concrete serialization is the mission’s EFGData and ThrData encoding.

import Definitions.hex_b4.hex_6a.Def_OptCorrEqEFG_GameTables
open OptCorrEqEFG OptCorrEqEFG.GameTables Turing.MultiTapeTM

theorem OptCorrEqEFG.threshold_table_codec :
    ∃ (read : List Bool → Data) (write : Data → List Bool),
      ComputableTidilyInPolyTime read encBits encData ∧
      ComputableTidilyInPolyTime write encData encBits ∧
      (∀ x : ThrInst, read x.1.encBool = GameTables.repr x.1) ∧
      ∀ d : Data, write d = (asThreshold d).encBool := by sorry
