-- Prove2me | Theorems.hex_ac.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_BT_BaseChangeOrder_isPullback_spec
-- name    : GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder.isPullback_spec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:29:25.651927+00:00
-- url     : https://prove2.me/theorems/acdedc69-257a-55a9-8755-1402f2d33a07
-- title:
--   Base Change Order: is Pullback spec
-- statement:
--   The Base Change Order construction uses the is Pullback spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BtOrderBaseChangeGeneric.lean#L136-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BtOrderBaseChangeGeneric.lean#L136-L158

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_ba.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqOfHopfEmbeddingStatement
import Definitions.hex_d7.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueBtOrderEmbeddingStatement
import Definitions.hex_26.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEmbeddingOpenImmersionStatement
import Definitions.hex_7d.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderScalarExtensionStatement
import Definitions.hex_34.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderIsHopfOrderNoetherianStatement
import Definitions.hex_62.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderBaseChangeGeneric
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
variable [IsDomain R] {R' : Type} [CommRing R'] [IsDomain R'] [Algebra R R']

theorem GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder.isPullback_spec {A : Subalgebra R (T → R)} {A' : Subalgebra R' (T → R')}
    (e : R' ⊗[R] A ≃ₐ[R'] A') :
    IsPullback (Spec.map (CommRingCat.ofHom (e.toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRight.toRingHom : A →+* R' ⊗[R] A))))
      (Spec.map (CommRingCat.ofHom (algebraMap R' A')))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by sorry
