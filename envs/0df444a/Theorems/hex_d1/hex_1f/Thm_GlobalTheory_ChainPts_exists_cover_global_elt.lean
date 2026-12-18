-- Prove2me | Theorems.hex_d1.hex_1f.Thm_GlobalTheory_ChainPts_exists_cover_global_elt
-- name    : GlobalTheory.ChainPts.exists_cover_global_elt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:22:16.754314+00:00
-- url     : https://prove2.me/theorems/d11f34f0-8237-56da-8c4e-e11280e731ac
-- title:
--   Chain Pts: exists cover global elt
-- statement:
--   The Chain Pts construction uses the exists cover global elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalModelRootsOfUnity.lean#L23-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalModelRootsOfUnity.lean#L23-L54

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_4e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRootStatement
import Definitions.hex_e2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeNonzeroInFunctionField
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelRootsOfUnity
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
open GlobalTheory.GroupBplus GlobalTheory.BplusDescent
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChainPts

theorem GlobalTheory.ChainPts.exists_cover_global_elt (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (B : GlobalTheory.Vert.Model O) (hB : GlobalTheory.IsNormalScheme B.X) (ρ : Kbar B.X)
    (hm : ∀ U : AffOp B.X, ρ ∈ integralClosure Γ(B.X, U.1) (Kbar B.X)) :
    ∃ (B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B) (γ : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp)
      (π : Γ(B'.X, ⊤)), GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧ (∀ U, Function.Injective (γ U)) ∧
      ∀ U : AffOp B.X, (γ U (resG B'.X le_top π) : Kbar B.X) = ρ := by sorry
