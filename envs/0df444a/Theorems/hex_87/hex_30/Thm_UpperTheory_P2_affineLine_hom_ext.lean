-- Prove2me | Theorems.hex_87.hex_30.Thm_UpperTheory_P2_affineLine_hom_ext
-- name    : UpperTheory.P2.affineLine_hom_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:51:53.46299+00:00
-- url     : https://prove2.me/theorems/87308f04-e7a3-45b8-9ae1-46955aa231f5
-- title:
--   P2: affine Line hom ext
-- statement:
--   The P2 construction uses the affine Line hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoChart.lean#L273-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoChart.lean#L273-L274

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

theorem UpperTheory.P2.affineLine_hom_ext {T : Scheme.{0}} {s s' : T ⟶ A1} (h : s.appTop.hom tA = s'.appTop.hom tA) : s = s' := by sorry
