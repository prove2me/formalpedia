-- Prove2me | Theorems.hex_b5.hex_0e.Thm_GlobalTheory_Mem_DatHecke_exists_isAnti
-- name    : GlobalTheory.Mem.DatHecke.exists_isAnti
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:03:55.187673+00:00
-- url     : https://prove2.me/theorems/b50ea70d-3869-526c-be25-12407a5a29ad
-- title:
--   Dat Hecke: exists is Anti
-- statement:
--   The Dat Hecke construction uses the exists is Anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCommonField.lean#L63-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCommonField.lean#L63-L94

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_6f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostEtaTildeCharacterExists
import Definitions.hex_5c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberFieldStatement
import Definitions.hex_e7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValuesStatement
import Definitions.hex_c6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBaseDataAdmissibleStatement
import Definitions.hex_22.hex_c1.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuProdtameeqone
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DatHecke
open Formalism.L2.Host (HChar embPsi)
open GlobalTheory.Mem.Chr (ConjPl CMData)
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.Mem.DatHecke.exists_isAnti (S : Finset (HeightOneSpectrum (𝓞 H.E))) (e : Tau R → ℚ)
    (θ : ∀ w : {w // w ∈ S}, (𝓞 H.E ⧸ w.1.asIdeal)ˣ →* ℂˣ)
    (hS : ∀ w ∈ S, ∃ i, ((H.g i : ℕ) : 𝓞 H.E) ∈ w.asIdeal)
    (hc : ∀ w ∈ S, ∀ w', ConjPl H.conj.toRingEquiv w w' → w' ∉ S)
    (hev : UpperTheory.MUQ (fun τ : Tau R => H.emb (τ : R.GG)) e)
    (hθ : ∀ ζ : (𝓞 H.E)ˣ, (∃ m : ℕ, 0 < m ∧ ((ζ : 𝓞 H.E) : H.E) ^ m = 1) →
      ∏ w : {w // w ∈ S}, θ w (Units.map (Ideal.Quotient.mk w.1.asIdeal).toMonoidHom ζ) = 1) :
    ∃ χ, IsAnti H S e θ χ := by sorry
