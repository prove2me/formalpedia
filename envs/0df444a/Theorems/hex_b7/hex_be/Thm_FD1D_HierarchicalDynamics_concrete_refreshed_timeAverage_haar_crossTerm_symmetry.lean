-- Prove2me | Theorems.hex_b7.hex_be.Thm_FD1D_HierarchicalDynamics_concrete_refreshed_timeAverage_haar_crossTerm_symmetry
-- name    : FD1D.HierarchicalDynamics.concrete_refreshed_timeAverage_haar_crossTerm_symmetry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:45:28.056899+00:00
-- url     : https://prove2.me/theorems/b7be56f2-4fb3-5e1a-a335-8eaa6ba80f5f
-- title:
--   Hierarchical Dynamics: concrete refreshed time Average haar cross Term symmetry
-- statement:
--   The uniform mixture of the first `T` refreshed iterates has one
--   time-preserving odd symmetry for every nonseparated coefficient pair.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L255-L293
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L255-L293

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics

theorem FD1D.HierarchicalDynamics.concrete_refreshed_timeAverage_haar_crossTerm_symmetry
    {L m T : ℕ} (a : ℝ) (ha : 0 < a) (hm : 0 < m) (hT : 0 < T) :
    ∀ i j, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        (FiniteLaw.timeAverage hT (fun t : Fin T =>
          (kernel (L := L) (m := m) a ha hm).iterate t.val
            (refreshedLaw L m))).OddSymmetry (fun z =>
              stateHaarCoefficient a z.2 i *
                stateHaarCoefficient a z.2 j) := by sorry
