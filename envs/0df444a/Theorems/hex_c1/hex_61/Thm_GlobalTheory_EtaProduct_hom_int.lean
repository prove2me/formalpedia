-- Prove2me | Theorems.hex_c1.hex_61.Thm_GlobalTheory_EtaProduct_hom_int
-- name    : GlobalTheory.EtaProduct.hom_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:06:19.478479+00:00
-- url     : https://prove2.me/theorems/c1618791-1d15-56b1-9625-0218b634b8b2
-- title:
--   Eta Product: hom int
-- statement:
--   The Eta Product construction uses the hom int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaTildeHeckeCharSplitMulSignOfNormFormula.lean#L36-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaTildeHeckeCharSplitMulSignOfNormFormula.lean#L36-L140

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.EtaProduct
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.EtaProduct.hom_int (s : E ≃ₐ[ℚ] E) {G : Type} [CommGroup G]
    (w : HeightOneSpectrum (𝓞 E) → G →* WithZero (Multiplicative ℤ)) (i : Eˣ →* G) (c : G →* G) (ψ : G →* Circle)
    (lam : ℕ →* ℂ) (hi : ∀ Q k, w Q (i k) = Q.valuation E (k : E))
    (h1 : ∀ y, (∀ Q, s • Q.asIdeal = Q.asIdeal → w Q y = 1) → ψ y = 1) (h2 : ∀ y, ψ (y * c y) = 1)
    (h3 : ∀ P : HeightOneSpectrum (𝓞 E), s • P.asIdeal = P.asIdeal → ∃ (t : 𝓞 E) (k : Eˣ) (B : Ideal (𝓞 E)), (k : E) = t ∧
      Ideal.span {t} = P.asIdeal * B * (s • B) ∧ (ψ (i k) : ℂ) = -1)
    (h4 : ∀ P : HeightOneSpectrum (𝓞 E), s • P.asIdeal = P.asIdeal → ∃ z, w P z = WithZero.exp (-1 : ℤ) ∧
      w P (c z) = WithZero.exp (-1 : ℤ) ∧ ∀ Q, Q ≠ P → w Q z = 1 ∧ w Q (c z) = 1)
    (h5 : ∀ P : HeightOneSpectrum (𝓞 E), (s • P.asIdeal = P.asIdeal →
        lam (Ideal.absNorm P.asIdeal) = -(Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ)) ∧
      (s • P.asIdeal ≠ P.asIdeal → lam (Ideal.absNorm P.asIdeal) = (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ)))
    (u : 𝓞 E) (k : Eˣ) (hk : (k : E) = u) :
    lam (Ideal.absNorm (Ideal.span {u})) = (ψ (i k) : ℂ) * (Real.sqrt (Ideal.absNorm (Ideal.span {u})) : ℂ) := by sorry
