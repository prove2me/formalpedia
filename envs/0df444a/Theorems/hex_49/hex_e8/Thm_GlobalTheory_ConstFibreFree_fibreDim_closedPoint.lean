-- Prove2me | Theorems.hex_49.hex_e8.Thm_GlobalTheory_ConstFibreFree_fibreDim_closedPoint
-- name    : GlobalTheory.ConstFibreFree.fibreDim_closedPoint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:30:20.285777+00:00
-- url     : https://prove2.me/theorems/49e8b3d8-f261-44d6-b179-f54f632860f8
-- title:
--   Const Fibre Free: fibre Dim closed Point
-- statement:
--   The Const Fibre Free construction uses the fibre Dim closed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRankAtStalkOfConstFibreDim.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRankAtStalkOfConstFibreDim.lean#L19-L30

import Mathlib
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_f3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRankAtStalkOfConstFibreDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConstFibreFree

theorem GlobalTheory.ConstFibreFree.fibreDim_closedPoint (O M : Type) [CommRing O] [IsLocalRing O] [AddCommGroup M]
    [Module O M] [Module.Finite O M] :
    fibreDim M (IsLocalRing.closedPoint O) =
      Module.finrank (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O ⊗[O] M) := by sorry
