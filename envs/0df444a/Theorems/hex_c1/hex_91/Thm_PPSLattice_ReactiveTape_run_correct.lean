-- Prove2me | Theorems.hex_c1.hex_91.Thm_PPSLattice_ReactiveTape_run_correct
-- name    : PPSLattice.ReactiveTape.run_correct
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:54:30.453937+00:00
-- url     : https://prove2.me/theorems/c1913de2-4679-54fc-b966-3d649c8bb9ee
-- title:
--   Polynomial-time realization and exact law of a bounded reactive tape runner
-- statement:
--   A stock polynomial-time one-step kernel yields a stock polynomial-time bounded reactive runner on a single fair tape, with the exact independently sampled recursive game law.
-- source:
--   Native finite-tape execution for the reactive PPS experiment in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_13.hex_da.Def_PPSLattice_ReactiveTape

theorem PPSLattice.ReactiveTape.run_correct (f : PPSLattice.ReactiveTape.Step) (hf : OAI.MetricKMedian.Binary.Automatic.Poly f) :
    OAI.MetricKMedian.Binary.Automatic.Poly (PPSLattice.ReactiveTape.run f) ∧
    ∀ (cfg : PPSLattice.ReactiveTape.Config) (fuel frame : QAlgorithms.Complexity.Str) (bit : Bool),
      (AvgPHETH.uniformDist (fuel.length*cfg.2.2.length+1)).map
        (fun tape => PPSLattice.ReactiveTape.run f (fuel,cfg,(false,bit,frame),tape)) =
      PPSLattice.ReactiveTape.law f cfg fuel.length frame := by sorry
