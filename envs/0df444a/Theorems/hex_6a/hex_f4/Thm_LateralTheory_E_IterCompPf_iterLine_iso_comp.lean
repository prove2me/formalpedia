-- Prove2me | Theorems.hex_6a.hex_f4.Thm_LateralTheory_E_IterCompPf_iterLine_iso_comp
-- name    : LateralTheory.E.IterCompPf.iterLine_iso_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:22.821136+00:00
-- url     : https://prove2.me/theorems/6af414f9-506a-5c56-85a9-05f03c986fe7
-- title:
--   Iter Comp Pf: iter Line iso comp
-- statement:
--   The Iter Comp Pf construction uses the iter Line iso comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IterCompPf.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IterCompPf.lean#L12-L18

import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut
import Definitions.hex_9b.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_IterCompPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut
open LateralTheory LateralTheory.E LateralTheory.E.IterCompPf

theorem LateralTheory.E.IterCompPf.iterLine_iso_comp {T S Y : Scheme.{0}} {k : T ⟶ S} (hk : IterLine k) (e : Y ⟶ T) [IsIso e] :
    IterLine (e ≫ k) := by sorry
