-- Prove2me | Theorems.hex_53.hex_91.Thm_LateralTheory_CohomologicalPurity_LeafAWCutTw_twF_loc
-- name    : LateralTheory.CohomologicalPurity.LeafAWCutTw.twF_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T13:58:22.870175+00:00
-- url     : https://prove2.me/theorems/53919b11-d8f5-531c-b8d1-5277ee06d515
-- title:
--   Leaf AWCut Tw: tw F loc
-- statement:
--   The Leaf AWCut Tw construction uses the tw F loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAWCutTw.lean#L51-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAWCutTw.lean#L51-L74

import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyLocalizationBasic
import Definitions.hex_b9.hex_c7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafLocalizationPropertiesOfComponents
import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
import Definitions.hex_9c.hex_8e.Def_Development_EtaleCohomology_TateTwists_TwFGenInjPf
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Definitions.hex_51.hex_83.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAWCutTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleFoundations
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafAWCutTw

theorem LateralTheory.CohomologicalPurity.LeafAWCutTw.twF_loc (q : ℕ) [NeZero q] (i : ℤ) (V : Scheme.{0}) (ζ : Prim q Γ(V, ⊤)) (x : (twF q i).obj Γ(V, ⊤)) :
    Loc V fun W h => ∃ c : ℕ, Sec.res h (ofRings.sec (twF q i) V x) = c • twGen i (ζ.map h.appTop.hom) := by sorry
