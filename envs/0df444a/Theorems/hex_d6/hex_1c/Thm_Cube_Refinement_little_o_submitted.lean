-- Prove2me | Theorems.hex_d6.hex_1c.Thm_Cube_Refinement_little_o_submitted
-- name    : Cube.Refinement.little_o_submitted
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-14T18:07:56.005528+00:00
-- url     : https://prove2.me/theorems/d61c4854-11ea-5f02-a518-7d8741c53175
-- title:
--   Exact DFT work is little-o of the submitted envelope
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps). Stub preamble opens Cube.Numerics/Multiscale/OAI.PowerSaving (as in source) so DFTProgram/cubeUpper resolve; statement verbatim.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_fb.hex_6c.Def_DSubmissionCubeRefinement
set_option autoImplicit false
open Cube.Numerics Multiscale OAI.PowerSaving Filter Asymptotics

namespace Cube.Refinement

theorem little_o_submitted :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =o[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp ((cubeUpper : ℝ) * Real.sqrt (Real.log (Real.log (n : ℝ)))))  := by sorry

end Cube.Refinement
