-- Prove2me | Theorems.hex_62.hex_75.Thm_GlobalTheory_NormSum_VacInt_exists_half_adele
-- name    : GlobalTheory.NormSum.VacInt.exists_half_adele
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:03:59.324428+00:00
-- url     : https://prove2.me/theorems/62757f9b-c26f-52bc-bd68-0a0d35704fc5
-- title:
--   Vac Int: exists half adele
-- statement:
--   The Vac Int construction uses the exists half adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Hilbert90IntegralIdelesOfMovedPrimes.lean#L268-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Hilbert90IntegralIdelesOfMovedPrimes.lean#L268-L300

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.VacInt
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped Pointwise
local notation "𝔸" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {E : Type} [Field E] [NumberField E]
local notation "𝒜" => E ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ
local notation "𝒮" => tensInt (F := ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ) (intOE E) (intAd ℚ)

theorem GlobalTheory.NormSum.VacInt.exists_half_adele (c : E ≃ₐ[ℚ] E) (hcc : c * c = 1) (P : ℕ → Prop)
    (h : ∀ q : ℕ, q.Prime → P q → ∀ I : Ideal (𝓞 E), I.IsPrime → (q : 𝓞 E) ∈ I → c • I ≠ I) :
    ∃ a ∈ 𝒮, ∃ r ∈ 𝒮, ∃ s ∈ 𝒮, eps E P * a = a ∧ a * sigR (c : E →ₐ[ℚ] E) 𝔸 a = (1 : E) ⊗ₜ[ℚ] unif * r ∧
      a + sigR (c : E →ₐ[ℚ] E) 𝔸 a = eps E P + (1 : E) ⊗ₜ[ℚ] unif * s := by sorry
