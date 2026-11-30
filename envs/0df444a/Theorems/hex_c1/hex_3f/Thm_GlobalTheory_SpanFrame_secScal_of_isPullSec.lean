-- Prove2me | Theorems.hex_c1.hex_3f.Thm_GlobalTheory_SpanFrame_secScal_of_isPullSec
-- name    : GlobalTheory.SpanFrame.secScal_of_isPullSec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:49:31.825826+00:00
-- url     : https://prove2.me/theorems/c13fbab5-ddc8-43a2-9fbc-21e669f35f3e
-- title:
--   Span Frame: sec Scal of is Pull Sec
-- statement:
--   The Span Frame construction uses the sec Scal of is Pull Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecScalOfIsPullSec.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecScalOfIsPullSec.lean#L19-L29

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_eb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecScalOfIsPullSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SpanFrame
open GlobalTheory.AmpleSpan

theorem GlobalTheory.SpanFrame.secScal_of_isPullSec {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left} (hL : L.IsLB) (a : ℤ)
    {T T' : Over S} (k : T' ⟶ T) {s : LB.Sec (LPow A L a T)} {s' : LB.Sec (LPow A L a T')}
    (H : IsPullSec A L a (k ▷ A) (whiskerRight_snd k A) s s') :
    GeneratorPullback.SecScal L (fun _ : Fin 1 => (snd T' A).left) (fun _ => a) s' (fun _ : Fin 1 => (snd T A).left) (fun _ => a) s
      (k ▷ A).left 1 := by sorry
