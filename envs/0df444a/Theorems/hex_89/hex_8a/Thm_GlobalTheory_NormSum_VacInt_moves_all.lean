-- Prove2me | Theorems.hex_89.hex_8a.Thm_GlobalTheory_NormSum_VacInt_moves_all
-- name    : GlobalTheory.NormSum.VacInt.moves_all
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:04:02.909202+00:00
-- url     : https://prove2.me/theorems/898ad2e0-386c-5cc5-b5aa-cb1cdd6c303b
-- title:
--   Vac Int: moves all
-- statement:
--   The Vac Int construction uses the moves all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Hilbert90IntegralIdelesOfMovedPrimes.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Hilbert90IntegralIdelesOfMovedPrimes.lean#L19-L36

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
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.NormSum.VacInt.moves_all [IsGalois ℚ E] (c : E ≃ₐ[ℚ] E) (hc : ∀ g : E ≃ₐ[ℚ] E, c * g = g * c) {q : ℕ} (hq : q.Prime)
    {P Q : Ideal (𝓞 E)} (hP : P.IsPrime) (hQ : Q.IsPrime) (hqP : (q : 𝓞 E) ∈ P) (hqQ : (q : 𝓞 E) ∈ Q)
    (h : c • P ≠ P) : c • Q ≠ Q := by sorry
