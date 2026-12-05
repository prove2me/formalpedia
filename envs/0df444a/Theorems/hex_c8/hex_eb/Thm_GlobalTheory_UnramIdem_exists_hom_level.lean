-- Prove2me | Theorems.hex_c8.hex_eb.Thm_GlobalTheory_UnramIdem_exists_hom_level
-- name    : GlobalTheory.UnramIdem.exists_hom_level
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:18.806871+00:00
-- url     : https://prove2.me/theorems/c8eb0e47-ac92-5f3a-b12a-8868f9f28c04
-- title:
--   Unram Idem: exists hom level
-- statement:
--   The Unram Idem construction uses the exists hom level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIntegersTensorEqLetterwiseProductAinf.lean#L286-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIntegersTensorEqLetterwiseProductAinf.lean#L286-L311

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.UnramIdem
variable {l : ℕ} [Fact l.Prime]
variable {K LL : FinExt l} {ι : Type} [Fintype ι] (emb : ι → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1))

theorem GlobalTheory.UnramIdem.exists_hom_level (hcard : Module.finrank ℚ_[l] ↥(K0 K) ≤ Fintype.card ι)
    [FiniteDimensional ℚ_[l] ↥(K0 K)] {M : ℕ}
    (hsep : ∀ i j, i ≠ j → ∃ w : ↥(K0 K), w ^ M = 1 ∧ emb i w ≠ emb j w)
    (N : ℕ) (hN : 0 < N) (hlN : ¬ l ∣ N) (hMN : M ∣ N) : ∃ (c : ↥(K0 K)) (xb : OCb l)
      (o : ι → ↥(OL LL)) (u : (ι → ↥(OL LL)) →ₐ[↥(OL LL)] RA LL), c ^ N = 1 ∧
      IsTiltOf (c : Om l) N xb ∧ (∀ i, ((o i : ↥(OL LL)) : ↥LL.1) = emb i c) ∧
      (∀ i j, i ≠ j → IsUnit (o i - o j)) ∧
      ∀ (c' : ↥(K0 K)) (m : ℕ), m ∣ N → c' ^ m = 1 → ∀ xb' : OCb l, IsTiltOf (c' : Om l) m xb' →
        ∀ o' : ι → ↥(OL LL), (∀ i, ((o' i : ↥(OL LL)) : ↥LL.1) = emb i c') →
          u o' = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] WittVector.teichmuller l xb' := by sorry
