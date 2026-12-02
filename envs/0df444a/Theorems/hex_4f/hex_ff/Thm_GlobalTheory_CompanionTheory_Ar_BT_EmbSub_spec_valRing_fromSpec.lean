-- Prove2me | Theorems.hex_4f.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_BT_EmbSub_spec_valRing_fromSpec
-- name    : GlobalTheory.CompanionTheory.Ar.BT.EmbSub.spec_valRing_fromSpec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:18:29.522191+00:00
-- url     : https://prove2.me/theorems/4fff8f91-f9b3-5592-ba94-b4049a9ba98b
-- title:
--   Emb Sub: spec val Ring from Spec
-- statement:
--   The Emb Sub construction uses the spec val Ring from Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BtOrderEmbeddingOpenCover.lean#L122-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BtOrderEmbeddingOpenCover.lean#L122-L129

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_ce.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqBtOrderTopStatement
import Definitions.hex_21.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrderStatement
import Definitions.hex_8b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemBtOrderIffBtSetStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_98.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderTranslationInvariantStatement
import Definitions.hex_91.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEmbeddingOpenCover
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.EmbSub

theorem GlobalTheory.CompanionTheory.Ar.BT.EmbSub.spec_valRing_fromSpec {B : Type} [CommRing B] {X : Scheme.{0}} (x : Spec (CommRingCat.of B) ⟶ X) {U : X.Opens}
    (hU : IsAffineOpen U) (h : ⊤ ≤ x ⁻¹ᵁ U) :
    Spec.map (CommRingCat.ofHom (valRing x U h)) ≫ hU.fromSpec = x := by sorry
