-- Prove2me | Theorems.hex_cc.hex_f9.Thm_GroundTheory_ProfCoh_LeibnizPairing_shiftLeft_sub_shiftRight
-- name    : GroundTheory.ProfCoh.LeibnizPairing.shiftLeft_sub_shiftRight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:50:45.654152+00:00
-- url     : https://prove2.me/theorems/ccf93d61-608b-5573-8c29-276878b69bfa
-- title:
--   Leibniz Pairing: shift Left sub shift Right
-- statement:
--   The Leibniz Pairing construction uses the shift Left sub shift Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ConeSymmetry.lean#L30-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ConeSymmetry.lean#L30-L89

import Mathlib
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_56.hex_e9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeSymmetry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.LeibnizPairing
variable {LA LB LC : CochainComplex (ModuleCat.{u} k) ℕ} (μLL : LeibnizPairing LA LB LC)
variable {KA KB KC LA' LB' : CochainComplex (ModuleCat.{u} k) ℕ} {fA : KA ⟶ LA} {fB : KB ⟶ LB}
  (ρA : KA ⟶ LA') (ρB : KB ⟶ LB') (μL : LeibnizPairing LA LB' LC) (μR : LeibnizPairing LA' LB LC)
  (hLL : ∀ {r s n : ℕ} (h : r + s = n) (u : LA.X r) (y : KB.X s),
    μL.μ h u ((ρB.f s).hom y) = μLL.μ h u ((fB.f s).hom y))
  (hRR : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (w : LB.X s),
    μR.μ h ((ρA.f r).hom x) w = μLL.μ h ((fA.f r).hom x) w)
include hLL hRR

theorem GroundTheory.ProfCoh.LeibnizPairing.shiftLeft_sub_shiftRight {r s m : ℕ} (h : r + s = m + 1) (x : KA.X r)
    (b : shiftNegOneX LA r) (y : KB.X s) (c : shiftNegOneX LB s)
    (hx : shiftNegOneSucc LA r ((fA.f r).hom x) + (shiftNegOneD LA r).hom b = 0)
    (hy : shiftNegOneSucc LB s ((fB.f s).hom y) + (shiftNegOneD LB s).hom c = 0) :
    μL.shiftLeft r s (m + 1) h b ((ρB.f s).hom y) -
        (-1 : k) ^ r • μR.shiftRight r s (m + 1) h ((ρA.f r).hom x) c =
      (shiftNegOneD LC m).hom ((-1 : k) ^ r • μLL.shiftBoth r s m h b c) := by sorry
