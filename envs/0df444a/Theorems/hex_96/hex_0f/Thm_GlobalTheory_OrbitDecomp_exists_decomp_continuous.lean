-- Prove2me | Theorems.hex_96.hex_0f.Thm_GlobalTheory_OrbitDecomp_exists_decomp_continuous
-- name    : GlobalTheory.OrbitDecomp.exists_decomp_continuous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:23:54.280916+00:00
-- url     : https://prove2.me/theorems/960f5de1-5894-5eaf-8d64-40b0e5f2e964
-- title:
--   Orbit Decomp: exists decomp continuous
-- statement:
--   The Orbit Decomp construction uses the exists decomp continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFiniteDecompositionStable.lean#L36-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFiniteDecompositionStable.lean#L36-L71

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_53.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteDecompositionStable
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbitDecomp
open GlobalTheory.HeisSchA GlobalTheory.DiffDecay GlobalTheory.XTermDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.OrbitDecomp.exists_decomp_continuous {T : Type} [TopologicalSpace T] [CompactSpace T] (Ψ : T → (κ → AF F) → ℂ)
    (hΨ : ∀ t, Ψ t ∈ schA F κ) (hc : ∀ l ∈ (adeleClass F).adm κ, Continuous fun t => l (Ψ t)) :
    ∃ (m : ℕ) (g : Fin m → (κ → Af F) → ℂ) (f : Fin m → T → SInf F κ), (∀ j, g j ∈ SB _) ∧
      (∀ t, Ψ t = ∑ j, pureA F (f j t) (g j)) ∧ ∀ j, Continuous (f j) := by sorry
