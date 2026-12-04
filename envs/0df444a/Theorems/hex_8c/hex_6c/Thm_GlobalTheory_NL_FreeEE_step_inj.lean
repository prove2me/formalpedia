-- Prove2me | Theorems.hex_8c.hex_6c.Thm_GlobalTheory_NL_FreeEE_step_inj
-- name    : GlobalTheory.NL.FreeEE.step_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:34:01.167571+00:00
-- url     : https://prove2.me/theorems/8c6c9ed0-7398-5132-8f19-85f31c12ae75
-- title:
--   Free EE: step inj
-- statement:
--   The Free EE construction uses the step inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleRingFreeOverFrobeniusImage.lean#L128-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleRingFreeOverFrobeniusImage.lean#L128-L177

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_69.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFree
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_63.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingFreeOverFrobeniusImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FreeEE
variable {A E : Type} [CommRing A] [CommRing E] (ι : A →+* E) (φE : E →+* E) {N : ℕ} (e : Fin N → A)

theorem GlobalTheory.NL.FreeEE.step_inj (p : ℕ) (π : A) (hπ : IsUnit (ι π)) (φA : A →+* A)
    (hφ : ∀ a, φE (ι a) = ι (φA a))
    (hd : ∀ (x : E) (k : ℕ), ∃ (a : A) (m : ℕ), x * ι (π ^ m) - ι a ∈ Ideal.span {(p : E) ^ k})
    (hs : ∀ (a : A) (k : ℕ), ι a ∈ Ideal.span {(p : E) ^ k} → ∃ b : A, a = (p : A) ^ k * b)
    (hb : ∀ y : A, ∃! c : Fin N → A, y = ∑ j, e j * φA (c j)) (c : Fin N → E)
    (hc : (p : E) ∣ comb ι φE e c) : ∀ j, (p : E) ∣ c j := by sorry
