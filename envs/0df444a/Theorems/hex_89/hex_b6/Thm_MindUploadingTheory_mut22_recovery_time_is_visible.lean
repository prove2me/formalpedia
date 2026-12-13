-- Prove2me | Theorems.hex_89.hex_b6.Thm_MindUploadingTheory_mut22_recovery_time_is_visible
-- name    : MindUploadingTheory.mut22_recovery_time_is_visible
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:26:11.883836+00:00
-- url     : https://prove2.me/theorems/89b61241-f098-55c8-8278-2c5755590cb4
-- title:
--   B05-L1: equal first pulses do not fix the next response
-- statement:
--   Positive weight and positive release exclude silent synapses. With equal weight, release fraction and initial resource but different positive recovery times, the first pulse agrees and every strictly positive paired-pulse interval separates the second responses, including the initially depleted case.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source B05, including B05-L1/L2. The depletion-only event model is fixed explicitly; the exact recovery formula and continuous-measurement lower bound are derived exercises, not attributed to the original physiological experiment.

import Definitions.hex_5d.hex_e6.Def_MUT_ShortTermSynapse
open scoped BigOperators
open Set Filter

namespace MindUploadingTheory

theorem mut22_recovery_time_is_visible (p q : MUT_STPParameter) (hp : MUT_STPValid p) (hq : MUT_STPValid q)
    (hw : 0 < p.weight) (hU : 0 < p.release)
    (hweight : p.weight = q.weight) (hrelease : p.release = q.release)
    (hinitial : p.initial = q.initial) (htau : p.recovery ≠ q.recovery)
    (d : ℝ) (hd : 0 < d) :
    MUT_STPAmplitude p p.initial = MUT_STPAmplitude q q.initial ∧
    MUT_STPAmplitude p (MUT_STPNext p p.initial d) ≠
      MUT_STPAmplitude q (MUT_STPNext q q.initial d) := by sorry

end MindUploadingTheory
