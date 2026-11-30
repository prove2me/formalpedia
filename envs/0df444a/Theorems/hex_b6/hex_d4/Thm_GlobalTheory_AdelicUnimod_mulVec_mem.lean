-- Prove2me | Theorems.hex_b6.hex_d4.Thm_GlobalTheory_AdelicUnimod_mulVec_mem
-- name    : GlobalTheory.AdelicUnimod.mulVec_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:41:12.784486+00:00
-- url     : https://prove2.me/theorems/b6d414c7-e9de-5c26-9819-b68d7fec9691
-- title:
--   Adelic Unimod: mul Vec mem
-- statement:
--   The Adelic Unimod construction uses the mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicUnitaryHaarBiInvariant.lean#L622-L634
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicUnitaryHaarBiInvariant.lean#L622-L634

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain Formalism.UG
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AdelicUnimod

theorem GlobalTheory.AdelicUnimod.mulVec_mem {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {S : Type} [CommRing S]
    [Algebra S A] (R : Subring A) (Λ : Submodule S (n → A)) (u v : Aˣ)
    (hu : ∀ w : n → A, (∀ i, w i ∈ R) → (fun i => (u : A) * w i) ∈ Λ) (hv : ∀ w ∈ Λ, ∀ i, (v : A) * w i ∈ R)
    {k X : Matrix n n A} {c : A} (hk : k - 1 = c • X)
    (hX : ∀ i j, c * (((u⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A) * X i j) ∈ R) {y : n → A} (hy : y ∈ Λ) : k *ᵥ y ∈ Λ := by sorry
