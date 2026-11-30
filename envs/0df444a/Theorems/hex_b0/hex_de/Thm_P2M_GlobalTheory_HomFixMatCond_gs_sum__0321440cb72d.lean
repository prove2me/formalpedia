-- Prove2me | Theorems.hex_b0.hex_de.Thm_P2M_GlobalTheory_HomFixMatCond_gs_sum__0321440cb72d
-- name    : P2M_GlobalTheory_HomFixMatCond_gs_sum__0321440cb72d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:46.488311+00:00
-- url     : https://prove2.me/theorems/b0def452-90b8-5e1d-89a1-221def8067db
-- title:
--   P2 M Global Theory Hom Fix Mat Cond gs sum  0321440cb72d: P2 M Global Theory Hom Fix Mat Cond gs sum  0321440cb72d
-- statement:
--   The P2 M Global Theory Hom Fix Mat Cond gs sum  0321440cb72d construction uses the P2 M Global Theory Hom Fix Mat Cond gs sum  0321440cb72d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestHomMatrixGeneratesNormalised.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestHomMatrixGeneratesNormalised.lean#L37-L39

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestHomMatrixGeneratesNormalised
import Theorems.hex_32.hex_b0.Thm_P2M_GlobalTheory_AmpleSpan_gs_sum__9b55f2a6bb42

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixMatCond

theorem P2M_GlobalTheory_HomFixMatCond_gs_sum__0321440cb72d {X Y : Scheme.{0}} (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : f y ∈ U) {n : ℕ}
    (a : Fin n → Γ(X, U)) : gs f y U (∑ i, a i) = ∑ i, gs f y U (a i) := by sorry

alias «GlobalTheory».«HomFixMatCond».«gs_sum'» := P2M_GlobalTheory_HomFixMatCond_gs_sum__0321440cb72d
