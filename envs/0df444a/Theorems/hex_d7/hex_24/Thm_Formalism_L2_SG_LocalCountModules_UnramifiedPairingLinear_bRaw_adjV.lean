-- Prove2me | Theorems.hex_d7.hex_24.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_bRaw_adjV
-- name    : Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.bRaw_adjV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:38:09.977227+00:00
-- url     : https://prove2.me/theorems/d724e138-c869-477a-a145-b9ff2a0f4ea3
-- title:
--   Unramified Pairing Linear: b Raw adj V
-- statement:
--   The Unramified Pairing Linear construction uses the b Raw adj V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/ProjPSurjective.lean#L104-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/ProjPSurjective.lean#L104-L118

import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_50.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_ProjPSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
variable {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O}
variable (hcj : ∀ x, cj (cj x) = x) (hO : ∀ x ∈ O, cj x ∈ O)
  (hu₁ : IsUnit (Z₁.map O.subtype).det) (hu₂ : IsUnit (Z₂.map O.subtype).det)
include hcj hO hu₁ hu₂

theorem Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.bRaw_adjV (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (hb : γ (bCls Z₁) = bCls Z₂)
    (he : γ (eCl Z₁) = eCl Z₂) {y y₂ : Fin (r + 1) → O}
    (h : γ (Submodule.Quotient.mk y) = Submodule.Quotient.mk y₂) (y' : Fin (r + 1) → O) :
    bRaw O cj Z₂ y₂ (adjV O cj hO hu₁ γ hb he y') - bRaw O cj Z₁ y y' ∈ O := by sorry
