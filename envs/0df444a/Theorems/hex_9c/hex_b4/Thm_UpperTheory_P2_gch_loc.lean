-- Prove2me | Theorems.hex_9c.hex_b4.Thm_UpperTheory_P2_gch_loc
-- name    : UpperTheory.P2.gch_loc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:51:22.324957+00:00
-- url     : https://prove2.me/theorems/9cb47522-aaa6-51db-afa1-bb056c7ec1bb
-- title:
--   P2: gch loc
-- statement:
--   The P2 construction uses the gch loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoChart.lean#L234-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoChart.lean#L234-L246

import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AffineLineHomExistsUniqueOfGlobalSection
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
import Definitions.hex_3f.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyIsUnitOrIsUnitOfSpanPairEqTop
import Definitions.hex_07.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EpiFreeBiprodDescOfZariskiLocallySurjective
import Definitions.hex_ee.hex_57.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E : Spc}

theorem UpperTheory.P2.gch_loc {p : ℕ} {U : Scheme.{0}} (y : Sx (E ⨯ Dv 2) p U) :
    Loc U fun V g => (∃ z : Sx (WS E A1) p V, z.map (gch 0) = y.res g) ∨ ∃ z : Sx (WS E A1) p V, z.map (gch 1) = y.res g := by sorry
