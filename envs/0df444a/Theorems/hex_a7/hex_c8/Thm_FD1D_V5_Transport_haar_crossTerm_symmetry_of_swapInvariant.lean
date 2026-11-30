-- Prove2me | Theorems.hex_a7.hex_c8.Thm_FD1D_V5_Transport_haar_crossTerm_symmetry_of_swapInvariant
-- name    : FD1D.V5.Transport.haar_crossTerm_symmetry_of_swapInvariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:11:31.707088+00:00
-- url     : https://prove2.me/theorems/a7c8c7b2-8543-531d-88d9-7da25d8385ab
-- title:
--   Transport: haar cross Term symmetry of swap Invariant
-- statement:
--   The Transport construction uses the haar cross Term symmetry of swap Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L385-L402
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L385-L402

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.haar_crossTerm_symmetry_of_swapInvariant
    (a : ℝ)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (FD1D.TreeSymmetry.inventorySwap d.isLt v)) :
    ∀ i j, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun x =>
          stateHaarCoefficient a x i *
            stateHaarCoefficient a x j) := by sorry
