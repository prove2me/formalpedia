-- Prove2me | Theorems.hex_6e.hex_e8.Thm_GlobalTheory_ConeArchBCont_exists_bound_of_pointwise
-- name    : GlobalTheory.ConeArchBCont.exists_bound_of_pointwise
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:26:45.412756+00:00
-- url     : https://prove2.me/theorems/6ee8740a-940c-511a-a664-6028ca44235b
-- title:
--   Cone Arch BCont: exists bound of pointwise
-- statement:
--   The Cone Arch BCont construction uses the exists bound of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerLocalPartConfigBFirst.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerLocalPartConfigBFirst.lean#L24-L41

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactZeroInf
import Definitions.hex_78.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerGlobalEval
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeminormWeylAlg
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_f3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartConfigBFirst
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine GlobalTheory.ThK.RealB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeArchBCont
open GlobalTheory.ConeArchB GlobalTheory.ArchUniq GlobalTheory.RealWeil
open scoped Classical

theorem GlobalTheory.ConeArchBCont.exists_bound_of_pointwise {D₁ D₂ : Type} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
    [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] {ι : Type} (A : ι → SchwartzMap D₁ ℂ →L[ℂ] SchwartzMap D₂ ℂ)
    (h : ∀ f (a n : ℕ), ∃ C : ℝ, ∀ i, SchwartzMap.seminorm ℂ a n (A i f) ≤ C) (a n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), ∀ i f,
      SchwartzMap.seminorm ℂ a n (A i f) ≤ C * (s.sup (schwartzSeminormFamily ℂ D₁ ℂ)) f := by sorry
