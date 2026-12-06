-- Prove2me | Theorems.hex_b2.hex_9e.Thm_GlobalTheory_PointGroup_exists_pol
-- name    : GlobalTheory.PointGroup.exists_pol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:52:55.245997+00:00
-- url     : https://prove2.me/theorems/b29ee1ac-496a-5838-9a4e-ba8940a78df8
-- title:
--   Point Group: exists pol
-- statement:
--   The Point Group construction uses the exists pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegrallyClosedInOfIntegers.lean#L134-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegrallyClosedInOfIntegers.lean#L134-L183

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedInOfIntegers
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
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
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O]
  {ε : PreTilt O p} {hε : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsPrimitiveSystem ε}
variable [Algebra ℤ_[p] O]

theorem GlobalTheory.PointGroup.exists_pol (SW : GlobalTheory.Published.ScholzeWeinsteinB) (hv : v.Integers O)
    (H : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.HodgeTateSandwichAt hε) (G : PDivGroup p O) (ζ : (PDivGroup.mu p O).Tate)
    (B : G.Tate →ₗ[ℤ_[p]] G.dual.Tate →ₗ[ℤ_[p]] ℤ_[p]) (hB : ∀ s χ, pairing G O s χ = B s χ • ζ)
    (hB1 : Function.Surjective B) (hB2 : Function.Bijective B.flip) (hk : KerIsLie G B)
    (β : LinearMap.BilinForm ℤ_[p] G.Tate) (hβ : Function.Bijective β.flip)
    (hL : ∀ z, G.hodgeTateLinear z = 0 ↔
      ∀ x, G.hodgeTateLinear x = 0 → β.baseChange O x z = 0) :
    ∃ pol : G ≅ G.dual, ∀ s t, pairing G O s (tateMap G G.dual O pol.hom t) = β s t • ζ := by sorry
