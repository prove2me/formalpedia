-- Prove2me | Theorems.hex_d9.hex_65.Thm_GlobalTheory_HWL_Cmp_OpenDisc_exists_disc
-- name    : GlobalTheory.HWL.Cmp.OpenDisc.exists_disc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:59:43.666497+00:00
-- url     : https://prove2.me/theorems/d9656a5b-7bca-5c62-af64-cf32ce4cf5df
-- title:
--   Open Disc: exists disc
-- statement:
--   The Open Disc construction uses the exists disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L224-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L224-L313

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_0c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeffSubstLe
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.OpenDisc
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {n : ℕ}
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {Γ : GamS P K s LL}
set_option maxHeartbeats 1600000

theorem GlobalTheory.HWL.Cmp.OpenDisc.exists_disc (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K : FinExt l) (s : ℕ) (LL : FinExt l) (_ : Good K s LL) (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R)
    (_ : IoW I) (β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B) (hβ : IsBeta AI β)
    (J : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)) → ↥LL.1 ⊗[ℚ_[l]] P.R.B) (hJ : IsEval I β J)
    (h : ∀ (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1), (∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) →
      ∀ a : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)), IsExp ζ (toLL a i) (R.lev i ζ a))
    (hlet : ∀ (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (c : ↥(K0 K)),
      ((1 : ↥LL.1) ⊗ₜ[ℚ_[l]] algebraMap ↥(K0 K) P.R.B c) * β (I.io (letE i)) = Γ.emb i c • β (I.io (letE i))) :
    ∃ D : Disc R (β.comp I.io.toRingHom) ((((l : ℚ_[l]) ^ s)⁻¹) • P.ιB P.tB)
        (algebraMap (Om l) P.R.BdR (P.ζQ s)),
      (∀ a : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)), (∀ i, Conv (a i)) → a ∈ D.C) ∧
        (D.t : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K))) = fun _ => logS LL := by sorry
