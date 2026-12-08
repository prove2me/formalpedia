-- Prove2me | Theorems.hex_72.hex_09.Thm_GlobalTheory_FinPl_OffModel_isS_unique
-- name    : GlobalTheory.FinPl.OffModel.isS_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:51:50.23089+00:00
-- url     : https://prove2.me/theorems/7209afb5-4b28-54e1-a2b1-2423de4b0701
-- title:
--   Off Model: is S unique
-- statement:
--   The Off Model construction uses the is S unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsRamNeZero.lean#L103-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsRamNeZero.lean#L103-L108

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsRamNeZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.OffModel
variable {D : D7} {u : D.what₂.Word} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type}
variable {d : Dat D u} {o : OffDat d k ι}

theorem GlobalTheory.FinPl.OffModel.isS_unique (R : RdT o) {j : ℕ} (hj : j ≤ D.R.m) {ψ ψ' : Col D u j} (h : ψ ∈ d.Ram j) (h' : ψ' ∈ d.Ram j)
    (e : ∀ y, d.rd j ψ y = d.rd j ψ' y) : ψ = ψ' := by sorry
