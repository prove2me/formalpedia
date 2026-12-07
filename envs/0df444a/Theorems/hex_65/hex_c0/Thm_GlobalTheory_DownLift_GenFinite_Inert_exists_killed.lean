-- Prove2me | Theorems.hex_65.hex_c0.Thm_GlobalTheory_DownLift_GenFinite_Inert_exists_killed
-- name    : GlobalTheory.DownLift.GenFinite.Inert.exists_killed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:30:04.428151+00:00
-- url     : https://prove2.me/theorems/65c08fec-9caf-562a-a7b3-28dd831685ac
-- title:
--   Inert: exists killed
-- statement:
--   The Inert construction uses the exists killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLocalGenerationInertPlaceOffLevel.lean#L71-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLocalGenerationInertPlaceOffLevel.lean#L71-L105

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_4b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalPairActsOnVacuaByHeisenbergComb
import Definitions.hex_66.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweUnramifiedAllVacua
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnramifiedLocalPairOfInertWeilDatum
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_0e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperspecialFixesVacuaGoodInertPlace
import Definitions.hex_c6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationInertPlaceOffLevel
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenFinite GlobalTheory.DownLift.GenFinite.Inert
open GlobalTheory.Hk3
variable {L : Type} [Field L] [CharZero L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L]
  {ϖ : L} {σ : L →+* L} {q : ℕ} {δ : L} {n n' : ℕ} {JS : GL (Fin n) L} {JT : GL (Fin n') L} {ψ : AddChar L ℂ}
  {M : Type} [AddCommGroup M] [Module ℂ M] {ρ : Matrix (Fin n') (Fin n) L → Module.End ℂ M}
  {ω : Formalism.UG.UJ σ (JS : Matrix (Fin n) (Fin n) L) × Formalism.UG.UJ σ (JT : Matrix (Fin n') (Fin n') L) →* Module.End ℂ M}

theorem GlobalTheory.DownLift.GenFinite.Inert.exists_killed (hp : LocPair ϖ σ q δ JS JT ψ ρ ω) (𝒜 : Set (Module.End ℂ M))
    (h𝒜 : ∀ A ∈ 𝒜, ∀ x s, A (ρ x s) = ρ x (A s)) {ι : Type} [Fintype ι] (x : ι → Matrix (Fin n') (Fin n) L) (f : M)
    (hf : ∀ A ∈ 𝒜, A f = 0) (m : ℕ) : ∀ (W : Submodule ℂ M) [FiniteDimensional ℂ W], Module.finrank ℂ W = m → W ≤ vacSub ρ →
      ∀ t : ι → M, (∀ k, t k ∈ W) → ∑ k, ρ (x k) (t k) = f →
      ∃ t' : ι → M, (∀ k, LocVac ρ (t' k) ∧ ∀ A ∈ 𝒜, A (t' k) = 0) ∧ ∑ k, ρ (x k) (t' k) = f := by sorry
