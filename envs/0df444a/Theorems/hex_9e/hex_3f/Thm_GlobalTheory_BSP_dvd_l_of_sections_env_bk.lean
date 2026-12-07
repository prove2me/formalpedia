-- Prove2me | Theorems.hex_9e.hex_3f.Thm_GlobalTheory_BSP_dvd_l_of_sections_env_bk
-- name    : GlobalTheory.BSP.dvd_l_of_sections_env_bk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:57:13.671733+00:00
-- url     : https://prove2.me/theorems/9e3f9d5c-fad3-51c3-aed3-9c9a08d3312c
-- title:
--   BSP: dvd l of sections env bk
-- statement:
--   The BSP construction uses the dvd l of sections env bk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvdLOfGaloisSectionsBreuilKisinCoproduct.lean#L18-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvdLOfGaloisSectionsBreuilKisinCoproduct.lean#L18-L53

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_4e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinPrismCoproductStatement
import Definitions.hex_6d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeDvdAinfEnvelopeOfGaloisSectionsStatement
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOrientedPrismUniformizerFrameBreuilKisinHomStatement
import Definitions.hex_92.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopeDvdPrimeOfAinfStatement
import Definitions.hex_ff.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdLOfGaloisSectionsBreuilKisinCoproduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP
set_option maxHeartbeats 400000

theorem GlobalTheory.BSP.dvd_l_of_sections_env_bk : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (En : Env bk bk.prism (bk.toP bk.E) (bk.toP X)) (κ : Type) [Fintype κ] (x : κ → En.Q.A) (c : κ → κ → En.Q.A) (h : ℕ), (∀ j, BK.hf En.inl bk.E ^ h * x j = ∑ i, En.Q.D.φ (x i) * c i j) → (∀ (g : ↥(GK K)) (σ : Hom En.Q (ainfObj K)), σ.comp En.inl = bk.ι → σ.comp En.inr = (ainfHom K g).comp bk.ι → ∀ j, ((l : ℕ) : (ainfObj K).A) ∣ σ.f (x j)) → ∀ j, ((l : ℕ) : En.Q.A) ∣ x j := by sorry
