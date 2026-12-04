-- Prove2me | Theorems.hex_bc.hex_4d.Thm_GlobalTheory_CompRed_proj_typeSp
-- name    : GlobalTheory.CompRed.proj_typeSp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:52:22.000503+00:00
-- url     : https://prove2.me/theorems/bc4d5bab-826f-5ea8-8edb-f3675a413575
-- title:
--   Comp Red: proj type Sp
-- statement:
--   The Comp Red construction uses the proj type Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeSpacesOrthogonalOfClassSumInner.lean#L88-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeSpacesOrthogonalOfClassSumInner.lean#L88-L100

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_ab.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCongruenceConjContainsCongruence
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
import Definitions.hex_5c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPeterssonStatement
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWtExistsInvFormStatement
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompRed
open GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GQ L n) W}
variable {B : (GAf L n → W) →ₗ⋆[ℂ] (GAf L n → W) →ₗ[ℂ] ℂ}

theorem GlobalTheory.CompRed.proj_typeSp (hB : GlobalTheory.TypeOrthogonality.Good ρ B) {J : Subgroup (GAf L n)} {χ : J →* ℂˣ}
    {U : Submodule ℂ (GAf L n → W)} (hU : NG.IsSubrep ρ U) {x p : GAf L n → W} (hx : x ∈ NG.TypeSp ρ J χ)
    (hp : p ∈ U) (hxp : ∀ w ∈ U, B (x - p) w = 0) : p ∈ NG.TypeSp ρ J χ := by sorry
