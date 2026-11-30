-- Prove2me | Theorems.hex_c7.hex_d3.Thm_LateralTheory_E_ContIndPf_isCompact_lsup
-- name    : LateralTheory.E.ContIndPf.isCompact_lsup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:52.766156+00:00
-- url     : https://prove2.me/theorems/c7d3a329-4be6-52f5-b64a-13438927c1fb
-- title:
--   Cont Ind Pf: is Compact lsup
-- statement:
--   The Cont Ind Pf construction uses the is Compact lsup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L32-L37

import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf
import Definitions.hex_b1.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_ContIndPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.ContIndPf
variable {X : Scheme.{0}}

theorem LateralTheory.E.ContIndPf.isCompact_lsup (l : List X.Opens) (h : ∀ B ∈ l, IsCompact (B : Set X)) : IsCompact (lsup l : Set X) := by sorry
