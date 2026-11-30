-- Prove2me | Theorems.hex_4d.hex_1a.Thm_UpperTheory_P2_wc_val
-- name    : UpperTheory.P2.wc_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:51:20.233134+00:00
-- url     : https://prove2.me/theorems/4d1abe46-1c9d-54de-bb33-9bf0c2274df3
-- title:
--   P2: wc val
-- statement:
--   The P2 construction uses the wc val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoChart.lean#L253-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoChart.lean#L253-L253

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

theorem UpperTheory.P2.wc_val {S : Scheme.{0}} (T : Scheme.{0}) (y : Sx (WS E S) 0 T) : (wc T y : Γ(T, ⊤)) = cu pc y 0 := by sorry
