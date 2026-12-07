-- Prove2me | Theorems.hex_7a.hex_31.Thm_P2M_GlobalTheory_Prism_PullGal_pullJ___dd20db9d9ff8
-- name    : P2M_GlobalTheory_Prism_PullGal_pullJ___dd20db9d9ff8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:16:54.433217+00:00
-- url     : https://prove2.me/theorems/7a319bd3-5820-59c1-a6c4-55a11ce2783f
-- title:
--   P2 M Global Theory Prism Pull Gal pull J   dd20db9d9ff8: P2 M Global Theory Prism Pull Gal pull J   dd20db9d9ff8
-- statement:
--   The P2 M Global Theory Prism Pull Gal pull J   dd20db9d9ff8 construction uses the P2 M Global Theory Prism Pull Gal pull J   dd20db9d9ff8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealisesEtaleFCrystalPullbackGalois.lean#L254-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealisesEtaleFCrystalPullbackGalois.lean#L254-L297

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisesEtaleFCrystalPullbackGalois
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.Prism GlobalTheory.Prism.PullGal
variable {l : ℕ} [hl : Fact l.Prime]
variable {K : FinExt l} {E : FCrys l ↥(OL K)} {T : Type} [AddCommGroup T] [Module ℤ_[l] T]
  {ρ : ↥(GK K) → (T →ₗ[ℤ_[l]] T)}

theorem P2M_GlobalTheory_Prism_PullGal_pullJ___dd20db9d9ff8 {j : E.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T)}
    (hj : Realises K E (ainfObj K) (ainfId K) T ρ j) (g : GQ l) (σ : ↥(OL K) →+* ↥(OL K))
    (hσ : ∀ x, (((σ x : ↥K.1) : Om l)) = g ((x : ↥K.1) : Om l)) (ρg : T ≃ₗ[ℤ_[l]] T)
    (d₀ : ↥(ainfObj K).I) (hd : Ideal.span {(d₀ : (ainfObj K).A)} = (ainfObj K).I)
    (hd0 : (d₀ : (ainfObj K).A) ≠ 0) (x m : (E.pullback σ).M (ainfObj K)) (k : ℕ)
    (h : IsFrac (d₀ : (ainfObj K).A) ((E.pullback σ).Φ (ainfObj K) d₀ x) m k) :
    inclW l ((ainfId K) (d₀ : (ainfObj K).A)) ^ k •
        TensorProduct.map (frobW l).toLinearMap LinearMap.id (pullJ j g σ hσ ρg x) =
      pullJ j g σ hσ ρg m := by sorry

alias «GlobalTheory».«Prism».«PullGal».«pullJ_φ» := P2M_GlobalTheory_Prism_PullGal_pullJ___dd20db9d9ff8
