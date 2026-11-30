-- Prove2me | Theorems.hex_8d.hex_35.Thm_UpperTheory_P2_mkW_pe
-- name    : UpperTheory.P2.mkW_pe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:51:22.215555+00:00
-- url     : https://prove2.me/theorems/8d35baba-b6d5-5bab-9ba0-41b1fe55f296
-- title:
--   P2: mk W pe
-- statement:
--   The P2 construction uses the mk W pe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoChart.lean#L281-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoChart.lean#L281-L282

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

theorem UpperTheory.P2.mkW_pe {Y : Spc} {S : Scheme.{0}} (s : Y ⟶ sch.obj S) (e : Y ⟶ E) (c : Y ⟶ Dv 1) : mkW s e c ≫ pe = e := by sorry
