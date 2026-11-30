-- Prove2me | Theorems.hex_a2.hex_5b.Thm_LateralTheory_E_ContIndPf_lsup_le
-- name    : LateralTheory.E.ContIndPf.lsup_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:52.651513+00:00
-- url     : https://prove2.me/theorems/a25bf805-ee36-5c82-a0fe-cf9c6a4f0ae7
-- title:
--   Cont Ind Pf: lsup le
-- statement:
--   The Cont Ind Pf construction uses the lsup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L25-L30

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

theorem LateralTheory.E.ContIndPf.lsup_le {l : List X.Opens} {W : X.Opens} (h : ∀ B ∈ l, B ≤ W) : lsup l ≤ W := by sorry
