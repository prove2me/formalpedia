-- Prove2me | Theorems.hex_d7.hex_0c.Thm_GlobalTheory_NL_CompD_exists_conj
-- name    : GlobalTheory.NL.CompD.exists_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:34:36.005564+00:00
-- url     : https://prove2.me/theorems/d70cd651-254b-5c1d-9f2c-8faf84e57841
-- title:
--   Comp D: exists conj
-- statement:
--   The Comp D construction uses the exists conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamComponentWachLetterBasisFiltration.lean#L477-L487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamComponentWachLetterBasisFiltration.lean#L477-L487

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CompD
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)

theorem GlobalTheory.NL.CompD.exists_conj (K LL : FinExt l) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (σ₀ σ : ↥LL.1 →ₐ[ℚ_[l]] Om l)
    (h₀ : ∀ k, σ₀ (τ k) = (k : Om l)) (h : ∀ k, σ (τ k) = (k : Om l)) :
    ∃ g : ↥(GK K), ∀ c, (g : GQ l) (σ₀ c) = σ c := by sorry
