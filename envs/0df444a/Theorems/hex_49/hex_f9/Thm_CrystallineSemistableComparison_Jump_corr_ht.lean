-- Prove2me | Theorems.hex_49.hex_f9.Thm_CrystallineSemistableComparison_Jump_corr_ht
-- name    : CrystallineSemistableComparison.Jump.corr_ht
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:24.489+00:00
-- url     : https://prove2.me/theorems/49f968cb-cda1-5f1a-aa7d-62a342b50529
-- title:
--   Jump: corr ht
-- statement:
--   The Jump construction uses the corr ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeMatrices/HodgeMat.lean#L23-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeMatrices/HodgeMat.lean#L23-L48

import Mathlib
import Definitions.hex_9d.hex_f1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_HTSpecAllHodge
import Definitions.hex_b8.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeMatrices_HodgeMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions.Loc GlobalTheory.HTLink
open CrystallineSemistableComparison CrystallineSemistableComparison.Jump
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {X X' : Scheme.{0}} {q : X ⟶ Sp ↥K.1} {q' : X' ⟶ Sp ↥K.1} {n : ℕ}

theorem CrystallineSemistableComparison.Jump.corr_ht (F : Frame q n) (F' : Frame q' n) (Φ : Matrix (Fin F.d) F.Col ℂ_[l]) (Φ' : Matrix (Fin F'.d) F'.Col ℂ_[l])
    {p : X' ⟶ X} (hp : p ≫ q = q') {I : Type} [Fintype I] {t : I → (X' ⟶ X)} (ht : ∀ i, t i ≫ q = q') (a : I → ℤ)
    (np : F.etMat F' hp * Φ = Φ' * F.hodgeMat F' hp) (nt : ∀ i, F.etMat F' (ht i) * Φ = Φ' * F.hodgeMat F' (ht i))
    (hinj : Function.Injective (etPull hp n)) (TV : EtV q n →ₗ[ℚ_[l]] EtV q n)
    (TH : ∀ j : Fin (n + 1), HodgeV q n j →ₗ[↥K.1] HodgeV q n j)
    (hV : etPull hp n ∘ₗ TV = ∑ i, a i • etPull (ht i) n)
    (hH : ∀ j : Fin (n + 1), GlobalTheory.HodgeCoh.hodgePull hp j (n - j) ∘ₗ TH j = ∑ i, a i • GlobalTheory.HodgeCoh.hodgePull (ht i) j (n - j)) :
    (LinearMap.toMatrix F.b F.b TV).map (algebraMap ℚ_[l] ℂ_[l]) * Φ =
      Φ * (Matrix.blockDiagonal' fun j : Fin (n + 1) => LinearMap.toMatrix (F.c j) (F.c j) (TH j)).map (toC K) := by sorry
