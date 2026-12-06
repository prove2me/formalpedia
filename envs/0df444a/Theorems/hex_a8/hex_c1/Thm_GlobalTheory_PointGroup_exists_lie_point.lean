-- Prove2me | Theorems.hex_a8.hex_c1.Thm_GlobalTheory_PointGroup_exists_lie_point
-- name    : GlobalTheory.PointGroup.exists_lie_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:08:28.825829+00:00
-- url     : https://prove2.me/theorems/a8c1602c-8311-5d4b-8a9b-ae3876fccb5a
-- title:
--   Point Group: exists lie point
-- statement:
--   The Point Group construction uses the exists lie point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichLatticeRep.lean#L262-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichLatticeRep.lean#L262-L297

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_07.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPointStatement
import Definitions.hex_99.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePairingSandwichStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedInOfIntegers
import Definitions.hex_c4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichLatticeRep
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.PointGroup
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C] [Algebra ℤ_[p] O]
  [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] {Λ : Type} [CommRing Λ] [StarRing Λ]
  (P : Point p v O Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable {G : PDivGroup p O} (e : G.Tate ≃ₗ[ℤ_[p]] P.T)
variable (SW : GlobalTheory.Published.ScholzeWeinsteinB) (K : GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.KernelShape P)
  (hG : ∀ x, G.hodgeTateLinear x = 0 ↔ P.inclT (e.toLinearMap.baseChange O x) ∈ P.W)
include SW K hG
variable [IsDomain O] {ε : PreTilt O p} {hε : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsPrimitiveSystem ε}
  (H : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.HodgeTateSandwichAt hε) {ζ : (PDivGroup.mu p O).Tate}
  (hζ : Function.Bijective fun a : ℤ_[p] => a • ζ)
include H hζ

theorem GlobalTheory.PointGroup.exists_lie_point {G₁ : PDivGroup p O} (e₁ : G₁.Tate ≃ₗ[ℤ_[p]] P.tateGt)
    (l₁ : ReciprocityTheory.ChartRestriction.G.Pdiv.LieG P.Gt ≃ G₁.Lie) (c : P.T →ₗ[ℤ_[p]] G₁.dual.Tate)
    (hc : ∀ s t, pairing G₁ O s (c t) = pairT P.A P.eps (e₁ s : P.T) t • ζ)
    (hl : ∀ x t, l₁ x (dlog G₁ (c t)) = (P.al₀ t).1 x) :
    ∃ i : G₁ ⟶ G, (∀ s, e (tateMap G₁ G O i s) = e₁ s) ∧ Function.Bijective (lieMap G₁ G i) := by sorry
