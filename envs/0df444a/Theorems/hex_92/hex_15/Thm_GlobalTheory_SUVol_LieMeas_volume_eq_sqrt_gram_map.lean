-- Prove2me | Theorems.hex_92.hex_15.Thm_GlobalTheory_SUVol_LieMeas_volume_eq_sqrt_gram_map
-- name    : GlobalTheory.SUVol.LieMeas.volume_eq_sqrt_gram_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:04:56.109944+00:00
-- url     : https://prove2.me/theorems/9215a258-49f9-4f2c-b0ac-7e9950aa9916
-- title:
--   Lie Meas: volume eq sqrt gram map
-- statement:
--   The Lie Meas construction uses the volume eq sqrt gram map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianVolumeLieBasis.lean#L39-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianVolumeLieBasis.lean#L39-L80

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

theorem GlobalTheory.SUVol.LieMeas.volume_eq_sqrt_gram_map {ι κ W : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (f : (ι → κ → ℝ) ≃ₗ[ℝ] W) :
    (stdOrthonormalBasis ℝ W).toBasis.addHaar =
      ENNReal.ofReal (Real.sqrt |(Matrix.of fun p q : κ × ι => inner ℝ (f (Pi.single p.2 (Pi.single p.1 1)))
        (f (Pi.single q.2 (Pi.single q.1 1)))).det|) • Measure.map f volume := by sorry
