-- Prove2me | Theorems.hex_d2.hex_80.Thm_MindUploadingTheory_mut22_four_readouts_recover_parameters
-- name    : MindUploadingTheory.mut22_four_readouts_recover_parameters
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:26:45.330109+00:00
-- url     : https://prove2.me/theorems/d28035cc-e548-5fba-b799-a904a4b69a75
-- title:
--   B05-L2: exact reconstruction from four scalar amplitudes
-- statement:
--   For positive weight and release, use the original first pulse and three reset measurements: the reset first pulse q, and reset second pulses at d and 2d. If D1 and D2 are their deficits below q, then 0 < D2 < D1, and the displayed inverse formulas recover all four parameters. This is exact structural identification under ideal reset and noiseless amplitudes, not an estimate from merely waiting a finite time.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source B05, including B05-L1/L2. The depletion-only event model is fixed explicitly; the exact recovery formula and continuous-measurement lower bound are derived exercises, not attributed to the original physiological experiment.

import Definitions.hex_5d.hex_e6.Def_MUT_ShortTermSynapse
open scoped BigOperators
open Set Filter

namespace MindUploadingTheory

theorem mut22_four_readouts_recover_parameters (p : MUT_STPParameter) (hp : MUT_STPValid p)
    (hw : 0 < p.weight) (hU : 0 < p.release) (d : ℝ) (hd : 0 < d) :
    let y := MUT_STPReadout p d
    let q := y 1
    let D₁ := q - y 2
    let D₂ := q - y 3
    0 < D₂ ∧ D₂ < D₁ ∧ 0 < q ∧
    p.release = D₁^2 / (q * D₂) ∧
    p.weight = q^2 * D₂ / D₁^2 ∧
    p.recovery = -d / Real.log (D₂ / D₁) ∧
    p.initial = y 0 / q := by sorry

end MindUploadingTheory
