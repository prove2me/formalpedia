-- Prove2me | Theorems.hex_d9.hex_64.Thm_GlobalTheory_ChainDesc_DownRes_sq_of_span
-- name    : GlobalTheory.ChainDesc.DownRes.sq_of_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:03:05.916489+00:00
-- url     : https://prove2.me/theorems/d964395b-94ba-53b7-807b-757c8f45884d
-- title:
--   Down Res: sq of span
-- statement:
--   The Down Res construction uses the sq of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainQuasicoherentCoverCompat.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainQuasicoherentCoverCompat.lean#L50-L60

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_77.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBaseOf
import Definitions.hex_b7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainQuasicoherentCoverCompat
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.DownRes

theorem GlobalTheory.ChainDesc.DownRes.sq_of_span {A₁ A₂ B₁ B₂ L₁ L₂ N₁ N₂ : Type} [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [AddCommGroup L₁] [Module A₁ L₁] [AddCommGroup L₂] [Module A₂ L₂] [AddCommGroup N₁] [Module B₁ N₁] [AddCommGroup N₂]
    [Module B₂ N₂] {g₁ : A₁ →+* B₁} {g₂ : A₂ →+* B₂} {φ' : A₁ →+* A₂} {φ : B₁ →+* B₂} (hc : ∀ a, φ (g₁ a) = g₂ (φ' a))
    (l₁ : L₁ →ₛₗ[g₁] N₁) (l₂ : L₂ →ₛₗ[g₂] N₂) (l' : L₁ →ₛₗ[φ'] L₂) (l : N₁ →ₛₗ[φ] N₂) {T : Set L₁}
    (hT : Submodule.span A₁ T = ⊤) (k : ∀ y ∈ T, l (l₁ y) = l₂ (l' y)) (y : L₁) : l (l₁ y) = l₂ (l' y) := by sorry
