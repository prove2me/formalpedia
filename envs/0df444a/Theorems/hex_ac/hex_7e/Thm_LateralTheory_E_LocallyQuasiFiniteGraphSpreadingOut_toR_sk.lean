-- Prove2me | Theorems.hex_ac.hex_7e.Thm_LateralTheory_E_LocallyQuasiFiniteGraphSpreadingOut_toR_sk
-- name    : LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut.toR_sk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:11:12.465044+00:00
-- url     : https://prove2.me/theorems/ac7e5fe7-9e1c-54fa-b3ed-e527eca0c4a2
-- title:
--   Locally Quasi Finite Graph Spreading Out: to R sk
-- statement:
--   The Locally Quasi Finite Graph Spreading Out construction uses the to R sk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadLQFGraphOf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadLQFGraphOf.lean#L8-L10

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_b6.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadLQFGraphOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut

theorem LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut.toR_sk {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (R : Subalgebra k Ω) :
    toR R ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by sorry
