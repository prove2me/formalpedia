-- Prove2me | Theorems.hex_8d.hex_b6.Thm_GlobalTheory_T_prime_dvd_ainfEnvelope_of_galois_sections
-- name    : GlobalTheory.T.prime_dvd_ainfEnvelope_of_galois_sections
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:02:07.379427+00:00
-- url     : https://prove2.me/theorems/8db6ba09-17c0-543e-8525-c93eef25c86e
-- title:
--   T: prime dvd ainf Envelope of galois sections
-- statement:
--   The T construction uses the prime dvd ainf Envelope of galois sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeDvdAinfEnvelopeOfGaloisSectionsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeDvdAinfEnvelopeOfGaloisSectionsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeDvdAinfEnvelopeOfGaloisSections
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_6d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeDvdAinfEnvelopeOfGaloisSectionsStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prime_dvd_ainfEnvelope_of_galois_sections : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (En : Env bk (ainfObj K) (bk.ev bk.E) (bk.ev X)) (κ : Type) [Fintype κ] (x : κ → En.Q.A) (c : κ → κ → En.Q.A) (h : ℕ), (∀ j, En.inl.f (bk.ev bk.E) ^ h * x j = ∑ i, En.Q.D.φ (x i) * c i j) → (∀ (g : ↥(GK K)) (s : Hom En.Q (ainfObj K)), s.comp En.inl = Hom.id _ → s.comp En.inr = (ainfHom K g).comp bk.ι → ∀ j, ((l : ℕ) : (ainfObj K).A) ∣ s.f (x j)) → ∀ j, ((l : ℕ) : En.Q.A) ∣ x j := by sorry
