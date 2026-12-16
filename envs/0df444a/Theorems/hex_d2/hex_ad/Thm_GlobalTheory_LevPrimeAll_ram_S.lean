-- Prove2me | Theorems.hex_d2.hex_ad.Thm_GlobalTheory_LevPrimeAll_ram_S
-- name    : GlobalTheory.LevPrimeAll.ram_S
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:23:54.532192+00:00
-- url     : https://prove2.me/theorems/d2ad3875-3e0c-5848-80bb-865ea4ea5846
-- title:
--   Lev Prime All: ram S
-- statement:
--   The Lev Prime All construction uses the ram S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeesawLevelPrimeLawAllTuples.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeesawLevelPrimeLawAllTuples.lean#L34-L40

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_0e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLevelPrimeLawDoubleStepStatement
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeLawLastTwoStepsAllTuplesStatement
import Definitions.hex_42.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedOperatorsBijectiveAtPlaces
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawLevelPrimeLawAllTuples
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevPrimeAll
variable {D : D7}

theorem GlobalTheory.LevPrimeAll.ram_S {c : Comm D} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}
    (o : TDat c k ι) (hinj : Function.Injective fun i => (o.p i).v) (ε : ℕ → ι → 𝓀[k]ˣ) (j : ℕ) (φ : GA D (c.X j) → ℂ)
    (hφ : φ ∈ o.Ram j) : o.S ε j φ ∈ o.Ram j := by sorry
