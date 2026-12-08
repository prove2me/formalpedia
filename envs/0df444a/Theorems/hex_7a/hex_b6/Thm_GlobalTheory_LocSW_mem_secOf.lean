-- Prove2me | Theorems.hex_7a.hex_b6.Thm_GlobalTheory_LocSW_mem_secOf
-- name    : GlobalTheory.LocSW.mem_secOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:09:28.720277+00:00
-- url     : https://prove2.me/theorems/7ab6b229-3add-5732-9d4c-b9ede0fbd0ea
-- title:
--   Loc SW: mem sec Of
-- statement:
--   The Loc SW construction uses the mem sec Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemKFinOfIsLocallyConstant.lean#L212-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemKFinOfIsLocallyConstant.lean#L212-L215

import Mathlib
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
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
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.WeilM GlobalTheory.LocIntw
open GlobalTheory GlobalTheory.LocSW
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] [Invertible (2 : R)]
  (σ : E →ₐ[F] E) {n m : ℕ} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable {σ} {hQ : Q = StdUnn.blk4 0 1 (-1) 0} {C : TestClass R} {ψ : AddChar R ℂ} {JA : Matrix (Fin m) (Fin m) (R ⊗[F] E)}
  {χ : (R ⊗[F] E)ˣ →* Circle} {κ : Type} [Fintype κ] {d : LocDbx σ JA Q κ}
  {om : UG (conjR R σ) (JR R Q) →* Module.End ℂ ((κ → R) → ℂ)} {l : ((κ → R) → ℂ) →ₗ[ℂ] ℂ} {K : Subgroup (HA R σ Q)}
  {f : HA R σ Q → ℂ}
omit [Invertible (2 : R)]

theorem GlobalTheory.LocSW.mem_secOf : f ∈ secOf σ hQ C om l K ↔ ∃ φ ∈ C.sp κ,
    FiniteDimensional ℂ (Submodule.span ℂ {φ' | ∃ k ∈ K, φ' = om (toUG R σ hQ k) φ}) ∧
      f = fun g => l (om (toUG R σ hQ g) φ) := by sorry
