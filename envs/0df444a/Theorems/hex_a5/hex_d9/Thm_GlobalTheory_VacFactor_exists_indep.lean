-- Prove2me | Theorems.hex_a5.hex_d9.Thm_GlobalTheory_VacFactor_exists_indep
-- name    : GlobalTheory.VacFactor.exists_indep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:56:23.500511+00:00
-- url     : https://prove2.me/theorems/a5d98c29-fb2f-53d4-a8fc-41c6400858af
-- title:
--   Vac Factor: exists indep
-- statement:
--   The Vac Factor construction uses the exists indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemGaussianVacuaSpanOfVacuumEquations.lean#L91-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemGaussianVacuaSpanOfVacuumEquations.lean#L91-L121

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_fd.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsGaussEqZero
import Definitions.hex_4d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemGaussianVacuaSpanOfVacuumEquations
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.VacFactor
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d} {κ : Type} [Fintype κ]

theorem GlobalTheory.VacFactor.exists_indep {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) :
    ∃ (m : ℕ) (f : Fin m → SInf F κ) (g : Fin m → (κ → FiniteAdeleRing (𝓞 F) F) → ℂ),
      (∀ k, g k ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) ∧ LinearIndependent ℂ g ∧ Φ = ∑ k, pureA F (f k) (g k) := by sorry
