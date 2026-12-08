-- Prove2me | Theorems.hex_90.hex_b8.Thm_GlobalTheory_FinPl_ExtZero_isHalf_add
-- name    : GlobalTheory.FinPl.ExtZero.isHalf_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:32:35.49978+00:00
-- url     : https://prove2.me/theorems/90b8b32e-242b-597c-99d0-4eac8c39a155
-- title:
--   Ext Zero: is Half add
-- statement:
--   The Ext Zero construction uses the is Half add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExtendByZeroTargetTensorRowProduct.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExtendByZeroTargetTensorRowProduct.lean#L18-L20

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_68.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroTargetTensorRowProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer InDual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.ExtZero
variable {D : D7}

theorem GlobalTheory.FinPl.ExtZero.isHalf_add {e : AE D} {m n : ℕ} {x y : Mx D m n} (hx : IsHalf e x) (hy : IsHalf e y) : IsHalf e (x + y) := by sorry
