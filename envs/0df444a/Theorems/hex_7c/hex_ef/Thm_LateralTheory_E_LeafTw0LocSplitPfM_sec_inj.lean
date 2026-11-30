-- Prove2me | Theorems.hex_7c.hex_ef.Thm_LateralTheory_E_LeafTw0LocSplitPfM_sec_inj
-- name    : LateralTheory.E.LeafTw0LocSplitPfM.sec_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:01:17.862969+00:00
-- url     : https://prove2.me/theorems/7cefed05-fd49-5b0c-aeac-8ec9f5511f3f
-- title:
--   Leaf Tw0 Loc Split Pf M: sec inj
-- statement:
--   The Leaf Tw0 Loc Split Pf M construction uses the sec inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0GenFreeOf.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0GenFreeOf.lean#L16-L20

import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
import Definitions.hex_06.hex_c7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0GenFreeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocSplitPfM

theorem LateralTheory.E.LeafTw0LocSplitPfM.sec_inj {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) [Mono φ] (U : Scheme.{0}) :
    Function.Injective (fun x : Sec F U => Sec.map φ x) := by sorry
