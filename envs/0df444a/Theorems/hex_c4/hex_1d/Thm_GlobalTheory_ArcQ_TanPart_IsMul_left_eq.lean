-- Prove2me | Theorems.hex_c4.hex_1d.Thm_GlobalTheory_ArcQ_TanPart_IsMul_left_eq
-- name    : GlobalTheory.ArcQ.TanPart.IsMul.left_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:24:14.219875+00:00
-- url     : https://prove2.me/theorems/c41d345e-4b6a-51d5-8c68-fb595b20972a
-- title:
--   Is Mul: left eq
-- statement:
--   The Is Mul construction uses the left eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcPointTangentPart.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcPointTangentPart.lean#L21-L25

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusExtensionOverCompleteLocalDvr
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_bb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcPointTangentPart
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.Frames.ChgBC
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.TanPart
variable {B B' Z Z' : Scheme.{0}} {G : Over B} [GrpObj G] {G' : Over B'} [GrpObj G'] {f : B' ⟶ B}
  {φ : G'.left ⟶ G.left}

theorem GlobalTheory.ArcQ.TanPart.IsMul.left_eq {a b c : Z ⟶ G.left} (h : IsMul G a b c) {s : Z ⟶ B} (x y : Over.mk s ⟶ G)
    (hx : x.left = a) (hy : y.left = b) : (x * y).left = c := by sorry
