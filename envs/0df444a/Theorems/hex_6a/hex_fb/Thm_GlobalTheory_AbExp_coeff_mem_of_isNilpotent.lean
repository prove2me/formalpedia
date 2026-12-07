-- Prove2me | Theorems.hex_6a.hex_fb.Thm_GlobalTheory_AbExp_coeff_mem_of_isNilpotent
-- name    : GlobalTheory.AbExp.coeff_mem_of_isNilpotent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:18:59.461829+00:00
-- url     : https://prove2.me/theorems/6afbf5fa-b466-559c-8506-c775a48bf045
-- title:
--   Ab Exp: coeff mem of is Nilpotent
-- statement:
--   The Ab Exp construction uses the coeff mem of is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFunctionRadialLogDependence.lean#L19-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFunctionRadialLogDependence.lean#L19-L52

import Mathlib
import Definitions.hex_d4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeFunctionCharacterExpansionStatement
import Definitions.hex_a7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateFiniteDimMatrixCoefficientStatement
import Definitions.hex_5d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoefficientsMemStatement
import Definitions.hex_c7.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentTwistCharacterContinuousStatement
import Definitions.hex_0d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentPolynomialInLogStatement
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionRadialLogDependence
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
open GlobalTheory GlobalTheory.AbExp

theorem GlobalTheory.AbExp.coeff_mem_of_isNilpotent (G : Type) [CommGroup G] [TopologicalSpace G] (H : Set G) (L : G → ℂ)
    (hA : (∀ φ : G → ℂ, Continuous φ → (∀ s t, φ (s * t) = φ s + φ t) → (∀ γ ∈ H, φ γ = 0) → ∃ A : ℂ, ∀ t, φ t = A * L t)) (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (χ : G → ℂ)
    (hn : ∀ s, IsNilpotent (ρ s - χ s • (1 : Matrix (Fin d) (Fin d) ℂ))) (hH : ∀ γ ∈ H, ρ γ = 1)
    (hc : ∀ i j, Continuous fun s => ρ s i j) (i j : Fin d) :
    (fun s => ρ s i j) ∈ Submodule.span ℂ (Set.range fun p : (G →* ℂˣ) × ℕ => fun s : G => ((p.1 s : ℂˣ) : ℂ) * L s ^ p.2) := by sorry
