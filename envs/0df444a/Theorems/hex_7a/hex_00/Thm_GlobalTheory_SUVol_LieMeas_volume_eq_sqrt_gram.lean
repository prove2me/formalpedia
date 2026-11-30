-- Prove2me | Theorems.hex_7a.hex_00.Thm_GlobalTheory_SUVol_LieMeas_volume_eq_sqrt_gram
-- name    : GlobalTheory.SUVol.LieMeas.volume_eq_sqrt_gram
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:56:32.899135+00:00
-- url     : https://prove2.me/theorems/7a0099ad-3772-5596-b73b-1fcdaa25df20
-- title:
--   Lie Meas: volume eq sqrt gram
-- statement:
--   The Lie Meas construction uses the volume eq sqrt gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianVolumeLieBasis.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianVolumeLieBasis.lean#L24-L37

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

theorem GlobalTheory.SUVol.LieMeas.volume_eq_sqrt_gram {ι W : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (b : Module.Basis ι ℝ W) :
    (stdOrthonormalBasis ℝ W).toBasis.addHaar =
      ENNReal.ofReal (Real.sqrt |(Matrix.of fun p q => inner ℝ (b p) (b q)).det|) • b.addHaar := by sorry
