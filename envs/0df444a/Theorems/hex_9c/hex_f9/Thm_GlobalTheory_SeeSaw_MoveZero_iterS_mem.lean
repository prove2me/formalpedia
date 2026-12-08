-- Prove2me | Theorems.hex_9c.hex_f9.Thm_GlobalTheory_SeeSaw_MoveZero_iterS_mem
-- name    : GlobalTheory.SeeSaw.MoveZero.iterS_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:56:55.61328+00:00
-- url     : https://prove2.me/theorems/9cf9d4e4-d0f8-5458-9301-442a8862bc4e
-- title:
--   Move Zero: iter S mem
-- statement:
--   The Move Zero construction uses the iter S mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawKernelChainLevelPrimeOperatorToStepZero.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawKernelChainLevelPrimeOperatorToStepZero.lean#L85-L90

import Mathlib
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnitRatio
import Definitions.hex_aa.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawKernelChainLevelPrimeOperatorToStepZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.SeeSaw ValuativeRel IsLocalRing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.MoveZero
variable {D : D7} {c : Comm D} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}

theorem GlobalTheory.SeeSaw.MoveZero.iterS_mem (o : TDat c k ι) (t : Tup c) (ε : ℕ → ι → 𝓀[k]ˣ) (S₀ : (ι → 𝓀[k]ˣ) → t.Col 0 → t.Col 0)
    (hR : ReadS o t ε S₀) : ∀ i, ∀ ψ ∈ t.Ram 0, iterS S₀ ε i ψ ∈ t.Ram 0 := by sorry
