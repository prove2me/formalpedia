-- Prove2me | Theorems.hex_c3.hex_e7.Thm_GlobalTheory_DegCmp_isIntDeg_of_bounded_of_algHom
-- name    : GlobalTheory.DegCmp.isIntDeg_of_bounded_of_algHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:31:50.250228+00:00
-- url     : https://prove2.me/theorems/c3e71c78-676f-5a39-a19d-59b1d1027ecb
-- title:
--   Deg Cmp: is Int Deg of bounded of alg Hom
-- statement:
--   The Deg Cmp construction uses the is Int Deg of bounded of alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDegreeOfNormBound.lean#L29-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDegreeOfNormBound.lean#L29-L64

import Mathlib
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_57.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegralityStatement
import Definitions.hex_37.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDegreeOfNormBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.DegCmp
open Polynomial

theorem GlobalTheory.DegCmp.isIntDeg_of_bounded_of_algHom (K V Ω R : Type) [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]
    (ev : V →ₗ[K] Ω) [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R] (ι : R →ₐ[K] Ω) (σ : K →+* ℂ) (a : Ωˣ) (n τ : ℕ) (w : Fin n → V)
    (w' : Fin n → R) (t : Ω) (t' : R) (C : ℝ) (hw : ∀ i, ι (w' i) = (a : Ω) * ev (w i))
    (ht : ι t' = (a : Ω) ^ τ * t)
    (hb : ∀ φ : R →+* ℂ, φ.comp (algebraMap K R) = σ → ‖φ t'‖ ^ 2 ≤ C * (∑ i, ‖φ (w' i)‖ ^ 2) ^ τ) :
    IsIntDeg ev τ t := by sorry
