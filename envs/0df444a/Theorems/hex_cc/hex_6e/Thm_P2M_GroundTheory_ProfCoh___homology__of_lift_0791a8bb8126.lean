-- Prove2me | Theorems.hex_cc.hex_6e.Thm_P2M_GroundTheory_ProfCoh___homology__of_lift_0791a8bb8126
-- name    : P2M_GroundTheory_ProfCoh___homology__of_lift_0791a8bb8126
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:39:11.541355+00:00
-- url     : https://prove2.me/theorems/cc6e93a8-78ee-5ed1-afdf-b672c2144a4c
-- title:
--   P2 M Ground Theory Prof Coh   homology  of lift 0791a8bb8126: P2 M Ground Theory Prof Coh   homology  of lift 0791a8bb8126
-- statement:
--   The P2 M Ground Theory Prof Coh   homology  of lift 0791a8bb8126 construction uses the P2 M Ground Theory Prof Coh   homology  of lift 0791a8bb8126 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/Pairing.lean#L141-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/Pairing.lean#L141-L158

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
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
variable {SM SN : ShortComplex (CochainComplex (ModuleCat.{u} k) ℕ)}
  {P : CochainComplex (ModuleCat.{u} k) ℕ}

theorem P2M_GroundTheory_ProfCoh___homology__of_lift_0791a8bb8126 (hS : SM.ShortExact) (r : ℕ) (x₃ : SM.X₃.cycles r)
    (x₂ : SM.X₂.X r) (hx₂ : (SM.g.f r).hom x₂ = (SM.X₃.iCycles r).hom x₃)
    (x₁ : SM.X₁.cycles (r + 1))
    (hx₁ : (SM.f.f (r + 1)).hom ((SM.X₁.iCycles (r + 1)).hom x₁) = (SM.X₂.d r (r + 1)).hom x₂) :
    hS.δ r (r + 1) rfl ((SM.X₃.homologyπ r).hom x₃) = (SM.X₁.homologyπ (r + 1)).hom x₁ := by sorry

alias «GroundTheory».«ProfCoh».«δ_homologyπ_of_lift» := P2M_GroundTheory_ProfCoh___homology__of_lift_0791a8bb8126
