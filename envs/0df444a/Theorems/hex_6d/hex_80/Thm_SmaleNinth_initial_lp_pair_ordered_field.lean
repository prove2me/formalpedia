-- Prove2me | Theorems.hex_6d.hex_80.Thm_SmaleNinth_initial_lp_pair_ordered_field
-- name    : SmaleNinth.initial_lp_pair_ordered_field
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:20:02.454545+00:00
-- url     : https://prove2.me/theorems/6d80ddbe-d5c6-531b-b12f-5f3d20cf879a
-- title:
--   Produce complementary LP slack bases while retaining the original real instance
-- statement:
--   The actual initial LP circuit constructs and exports the two complementary slack bases over an arbitrary ordered field. The caller retains the untouched LP, a usable native address footprint and the exact row and kernel packets for the initial marked test.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Recovery/InitialPairParity.lean

import Definitions.hex_55.hex_a0.Def_OAILP_Recovery_InitialPairShared
import Definitions.hex_13.hex_a6.Def_OAILP_Recovery_PairBuilderPublish
import Definitions.hex_31.hex_65.Def_OAILP_Recovery_PairAccess

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Recovery
open scoped Matrix

theorem SmaleNinth.initial_lp_pair_ordered_field {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    ∃ (native caller : Memory K) (r s : ℕ) (D : Matrix (Fin r) (Fin (m+1)) K)
      (E : Matrix (Fin s) (Fin (m+1)) K),
      InitialPair.fragment.Run (fun _ : K => True)
        (Odd.memory (start [] ([] : List K)).memory (start [m,d] (lpInput A b)).memory)
        (InitialPair.fragmentTime m d) (Odd.memory native caller) ∧
      Footprint (PairBuilder.capacity (d+1) (m+1) 0-1) (native.atPC 0) ∧
      InitialPair.Retained A b caller ∧
      PairBuilder.Prepared false (InitialPair.layout m d) (slackColumns A b)ᵀ D E caller ∧ r ≤ d+1 := by sorry
