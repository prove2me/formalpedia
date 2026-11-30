-- Prove2me | Theorems.hex_78.hex_7e.Thm_GlobalTheory_SUVol_LieMeas_det_gram_eq_sq
-- name    : GlobalTheory.SUVol.LieMeas.det_gram_eq_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:56:22.465897+00:00
-- url     : https://prove2.me/theorems/787e3f23-cc34-57a7-bcc7-aac83199899c
-- title:
--   Lie Meas: det gram eq sq
-- statement:
--   The Lie Meas construction uses the det gram eq sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianVolumeLieBasis.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianVolumeLieBasis.lean#L13-L22

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_ec.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianVolumeLieBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.LieMeas
open MeasureTheory Matrix
open scoped ENNReal

theorem GlobalTheory.SUVol.LieMeas.det_gram_eq_sq {ι W : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (o : OrthonormalBasis ι ℝ W) (b : ι → W) :
    (Matrix.of fun p q => inner ℝ (b p) (b q)).det = (o.toBasis.det b) ^ 2 := by sorry
