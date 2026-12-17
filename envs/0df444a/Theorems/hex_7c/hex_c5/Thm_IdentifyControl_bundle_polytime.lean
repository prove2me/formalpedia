-- Prove2me | Theorems.hex_7c.hex_c5.Thm_IdentifyControl_bundle_polytime
-- name    : IdentifyControl.bundle_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:07:39.74641+00:00
-- url     : https://prove2.me/theorems/7cc5fbd2-00d3-5ce1-870f-b266583880d1
-- title:
--   The bundle-gadget construction of Theorem 4.11 is computable in polynomial time
-- statement:
--   The bundle-gadget construction of the proof of Theorem 4.11 can be carried out in polynomial time on instance codes.
--
--   Precisely: there is a function $h$ on words over the alphabet $\{0, 1, 2\}$ (bits and a separator) that is computable in polynomial time by a one-tape Turing machine (Cook's model) and maps the code of every instance $I = (D, s, t, \bar E, k)$ of the problem of Theorem C.4 to the code of the instance $(D', s, t, k + 2|\bar E|)$ of the problem of Theorem 4.11 produced by the bundle gadget:
--
--   $$
--   h\bigl(\mathrm{enc}(I)\bigr) = \mathrm{enc}\bigl(\mathrm{bundle}(I)\bigr).
--   $$
--
--   The construction replaces each arc $e = (u,v) \in \bar E$ by two new nodes and the five arcs $B_e = \{(u,u_e),(u,v_e),(u_e,v_e),(u_e,v),(v_e,v)\}$, so its output has size polynomial in the input size; this is the running-time half of the reduction in the proof of Theorem 4.11.
--
--   **Formalization Note** Codes are `CompletionInst.enc` and `BudgetInst.enc` (numbers in binary, least significant bit first, each followed by a separator; arc sets as incidence bit strings). Polynomial-time computability is the published `CookPvsNP.PolyTimeComputable`. The output instance is `bundleInst I` of the definition `IdentifyControl_BundleGadget`. Only the values of $h$ on codes of instances are constrained.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proof of Theorem 4.11, p. 27 (PDF 28): construction of D' and k' = k + 2|Ē| (polynomial-time reduction)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget

set_option autoImplicit false

namespace IdentifyControl

theorem bundle_polytime :
    ∃ h : List Sym → List Sym, CookPvsNP.PolyTimeComputable h ∧
      ∀ I : CompletionInst, h I.enc = (bundleInst I).enc := by sorry

end IdentifyControl
