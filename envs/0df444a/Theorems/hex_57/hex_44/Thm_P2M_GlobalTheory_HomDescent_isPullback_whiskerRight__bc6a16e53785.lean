-- Prove2me | Theorems.hex_57.hex_44.Thm_P2M_GlobalTheory_HomDescent_isPullback_whiskerRight__bc6a16e53785
-- name    : P2M_GlobalTheory_HomDescent_isPullback_whiskerRight__bc6a16e53785
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:58.890713+00:00
-- url     : https://prove2.me/theorems/5744eed2-3296-583c-bd40-3228c62e5f6a
-- title:
--   P2 M Global Theory Hom Descent is Pullback whisker Right  bc6a16e53785: P2 M Global Theory Hom Descent is Pullback whisker Right  bc6a16e53785
-- statement:
--   The P2 M Global Theory Hom Descent is Pullback whisker Right  bc6a16e53785 construction uses the P2 M Global Theory Hom Descent is Pullback whisker Right  bc6a16e53785 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentHomQuotientGaloisGroupScheme.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentHomQuotientGaloisGroupScheme.lean#L22-L29

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackDescentAlongGaloisCover
import Definitions.hex_91.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentHomQuotientGaloisGroupScheme
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.HomDescent
variable {S : Scheme.{0}}

theorem P2M_GlobalTheory_HomDescent_isPullback_whiskerRight__bc6a16e53785 {A A' : Over S} (q : A ⟶ A') (Y : Over S) :
    IsPullback (q ▷ Y).left (fst A Y).left (fst A' Y).left q.left := by sorry

alias «GlobalTheory».«HomDescent».«isPullback_whiskerRight'» := P2M_GlobalTheory_HomDescent_isPullback_whiskerRight__bc6a16e53785
