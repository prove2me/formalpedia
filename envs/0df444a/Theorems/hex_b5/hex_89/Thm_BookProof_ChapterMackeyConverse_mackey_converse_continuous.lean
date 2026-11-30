-- Prove2me | Theorems.hex_b5.hex_89.Thm_BookProof_ChapterMackeyConverse_mackey_converse_continuous
-- name    : BookProof.ChapterMackeyConverse.mackey_converse_continuous
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T20:50:55.262851+00:00
-- url     : https://prove2.me/theorems/b5897c61-aee9-46ca-98d3-b430c69e7571
-- title:
--   `BookProof.ChapterMackeyConverse.mackey_converse_continuous` (S : ContinuousImprimitivitySystem G X H) (ψ : H) (hcyc : IsCyclic S.P ψ) : ∃ (W : Lp ℂ 2 (pvmMeasure S.P ψ) ≃ₗᵢ[ℂ] H)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterMackeyConverse`.
--
--   `BookProof.ChapterMackeyConverse.mackey_converse_continuous` (S : ContinuousImprimitivitySystem G X H) (ψ : H) (hcyc : IsCyclic S.P ψ) : ∃ (W : Lp ℂ 2 (pvmMeasure S.P ψ) ≃ₗᵢ[ℂ] H) (u : G → X → ℂ), QuasiInvariant (pvmMeasure S.P ψ) G ∧ (∀ g x, ‖u g x‖ = 1) ∧ (∀ g, Measurable (u g)) ∧ (∀ (E : Set X) (hE : MeasurableSet E) (f : Lp ℂ 2 (pvmMeasure S.P ψ)), W (proj (pvmMeasure S.P ψ) hE f) = S.P.p E (W f)) ∧ (∀ (g : G) (f : Lp ℂ 2 (pvmMeasure S.P ψ)), ((W.symm (S.U g (W f))) : X → ℂ) =ᵐ[pvmMeasure S.P ψ] fun x => u g x * (sqrtDens (pvmMeasure S.P ψ) g x : ℂ) * (f : X → ℂ) (g⁻¹ • x))
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterMackeyConverse.mackey_converse_continuous`.

-- Generated from ChapterMackeyConverse.lean — theorem BookProof.ChapterMackeyConverse.mackey_converse_continuous
import Definitions.hex_3b.hex_43.Def_ChapterPvmMeasure
import Definitions.hex_a4.hex_4c.Def_ChapterPvmCyclicUnitary
import Definitions.hex_28.hex_18.Def_ChapterMackeyCocycle
import Mathlib
import Definitions.hex_83.hex_d8.Def_ChapterMackeyConverse
import Definitions.hex_0b.hex_35.Def_ChapterElectroweakFieldStrength
import Definitions.hex_64.hex_10.Def_ChapterMackeyQuasiInvariant
open BookProof.ChapterElectroweakFieldStrength
open BookProof.ChapterMackeyQuasiInvariant
open BookProof.ChapterMackeyConverse


open MeasureTheory
open scoped InnerProductSpace


open BookProof.ChapterPvmMeasure BookProof.ChapterMackeyQuasiInvariant
open BookProof.ChapterPvmCyclicUnitary BookProof.ChapterMackeyCocycle

variable {G X H : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem BookProof.ChapterMackeyConverse.mackey_converse_continuous (S : ContinuousImprimitivitySystem G X H) (ψ : H)
    (hcyc : IsCyclic S.P ψ) :
    ∃ (W : Lp ℂ 2 (pvmMeasure S.P ψ) ≃ₗᵢ[ℂ] H) (u : G → X → ℂ),
      QuasiInvariant (pvmMeasure S.P ψ) G ∧
      (∀ g x, ‖u g x‖ = 1) ∧ (∀ g, Measurable (u g)) ∧
      (∀ (E : Set X) (hE : MeasurableSet E) (f : Lp ℂ 2 (pvmMeasure S.P ψ)),
          W (proj (pvmMeasure S.P ψ) hE f) = S.P.p E (W f)) ∧
      (∀ (g : G) (f : Lp ℂ 2 (pvmMeasure S.P ψ)),
          ((W.symm (S.U g (W f))) : X → ℂ) =ᵐ[pvmMeasure S.P ψ]
            fun x => u g x * (sqrtDens (pvmMeasure S.P ψ) g x : ℂ) * (f : X → ℂ) (g⁻¹ • x)) := by sorry
