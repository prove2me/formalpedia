-- Prove2me | Theorems.hex_7d.hex_da.Thm_GlobalTheory_FinPl_RatioAA_colMul_add
-- name    : GlobalTheory.FinPl.RatioAA.colMul_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:44:20.466204+00:00
-- url     : https://prove2.me/theorems/7ddacd07-e184-5992-8f9f-34b54fed25ef
-- title:
--   Ratio AA: col Mul add
-- statement:
--   The Ratio AA construction uses the col Mul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticeLineRatioTransportOfColumnsCarryLines.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticeLineRatioTransportOfColumnsCarryLines.lean#L21-L23

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpecialLinearGeneratedByTransvections
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletion
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLineRatioTransportOfColumnsCarryLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.RatioAA
variable {D : D7}

theorem GlobalTheory.FinPl.RatioAA.colMul_add {m n : ℕ} (x : Mx D m n) (l : Fin n) (c c' : AE D) :
    colMul x l (c + c') = colMul x l c + colMul x l c' := by sorry
