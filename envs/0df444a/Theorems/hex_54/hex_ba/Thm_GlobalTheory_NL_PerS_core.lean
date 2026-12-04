-- Prove2me | Theorems.hex_54.hex_ba.Thm_GlobalTheory_NL_PerS_core
-- name    : GlobalTheory.NL.PerS.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:17:59.166914+00:00
-- url     : https://prove2.me/theorems/54ba3f0c-bf59-5ea3-a9b2-533cc0da8d48
-- title:
--   Per S: core
-- statement:
--   The Per S construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachImageDeRhamPlusComponentLevel.lean#L389-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachImageDeRhamPlusComponentLevel.lean#L389-L402

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_b0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulLeft
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_26.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.PerS
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {H : LocHW l P} {F : LocFon l P AI H}
  {K : FinExt l} {s : ℕ} {LL : FinExt l}
set_option maxHeartbeats 1000000

theorem GlobalTheory.NL.PerS.core (C : LocCmpT l P AI H F) (h : Good K s LL) (T : Lt K LL) (hT : IsCrys (P.PD K) T.ρ)
    (i : Let K) (ζ : ↥LL.1) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR)
    (hcomp : Comp H h i ζ τ ι) (hι : ∀ c, ι c ∈ (P.PD K).Fil 0) (m : ℕ)
    (hinj : Function.Injective (inclR LL)) (c : RW LL)
    (hc : c = (inclR LL ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] AI.π₁)) ^ m)
    (hS1 : ∀ x ∈ (H.W K s LL h).N T, ∃ y : TW (RA LL) T, TWincl (inclR LL) T y =
      TensorProduct.map (LinearMap.mulLeft ↥(OL LL) c) LinearMap.id ((F.E K s LL h).tie.jD T x))
    (hS2 : ∀ t : ↥T.L.T, (c ⊗ₜ[↥(OL LL)] t : TW (RW LL) T) ∈
      Submodule.span ↥(OL LL) {z : TW (RW LL) T | ∃ a : RA LL, ∃ y ∈ (H.W K s LL h).N T,
        z = TensorProduct.map (LinearMap.mulLeft ↥(OL LL) (inclR LL a)) LinearMap.id ((F.E K s LL h).tie.jD T y)}) :
    ∃ Ψ : ↥((H.W K s LL h).N T) → T.V ⊗[ℚ_[l]] P.R.BdR, (∀ x, Ψ x ∈ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) 0) ∧ (∀ z ∈ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) 0, ∃ (m : ℕ) (b : Fin m → P.R.BdR) (x : Fin m → ↥((H.W K s LL h).N T)), (∀ j, b j ∈ (P.PD K).Fil 0) ∧ z - ∑ j, mulVR T (b j) (Ψ (x j)) ∈ compKer T ι) ∧ ∀ (x : ↥((H.W K s LL h).N T)) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → ex C h T i ζ x r = 0) → ∃ c : ℤ, ∀ M : ℕ, mulVR T (tS P s ^ a) (Ψ x) - ∑ r ∈ Finset.range M, mulVR T (tS P s ^ r) (ιV (P.PD K) (LL := ↥LL.1) (V := T.V) (ex C h T i ζ x ((r : ℤ) - (a : ℤ)))) ∈ compKer T ι ⊔ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) ((M : ℤ) - c) := by sorry
