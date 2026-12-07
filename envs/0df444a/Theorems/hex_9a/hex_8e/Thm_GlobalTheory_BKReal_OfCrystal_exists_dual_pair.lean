-- Prove2me | Theorems.hex_9a.hex_8e.Thm_GlobalTheory_BKReal_OfCrystal_exists_dual_pair
-- name    : GlobalTheory.BKReal.OfCrystal.exists_dual_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:15:29.789476+00:00
-- url     : https://prove2.me/theorems/9a8ec9a6-e131-5149-9e6b-ba1f6ff6cee5
-- title:
--   Of Crystal: exists dual pair
-- statement:
--   The Of Crystal construction uses the exists dual pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinModuleBasisOfFCrystal.lean#L42-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinModuleBasisOfFCrystal.lean#L42-L113

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per PowerSeries
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.OfCrystal

theorem GlobalTheory.BKReal.OfCrystal.exists_dual_pair {A S W R V ι : Type} [CommRing A] [CommRing S] [CommRing W] [CommRing R]
    [AddCommGroup V] [Module R V] [Module W V] [Module A V] [Fintype ι] (ω : W →+* R) (g : A →+* R)
    (hW : ∀ (w : W) (v : V), w • v = ω w • v) (hA : ∀ (f : A) (v : V), f • v = g f • v) (ψ : S →+* W)
    (c : Module.Basis ι W V) (ε : R) (hε : ε * ε = ε) (N : AddSubgroup V)
    (hN : ∀ x, x ∈ N ↔ ∃ s : ι → S, x = ∑ i, ψ (s i) • c i) (hεN : ∀ x ∈ N, ε • x ∈ N)
    (hψ : ∀ s, ∃ f, ε * ω (ψ s) = ε * g f)
    (hgen : ∀ p : R → Prop, p 0 → (∀ w f, p (ω w * g f)) → (∀ r r', p r → p r' → p (r + r')) → ∀ r, p r)
    (hg : ∀ f, ∀ x ∈ N, g f • x ∈ N)
    (M : Submodule A V) (hM : ∀ x, x ∈ M ↔ x ∈ N ∧ ε • x = x) {m : ℕ} (β : Module.Basis (Fin m) A M) :
    ∃ (b : Fin m → V) (μ : Fin m → V →ₗ[R] R), (∀ k, b k ∈ N) ∧
      (∀ j k, μ j (b k) = if j = k then ε else 0) ∧ (∀ x, ∑ j, μ j x • b j = ε • x) ∧
      ∀ x ∈ N, ∀ j, ∃ f, μ j x = ε * g f := by sorry
