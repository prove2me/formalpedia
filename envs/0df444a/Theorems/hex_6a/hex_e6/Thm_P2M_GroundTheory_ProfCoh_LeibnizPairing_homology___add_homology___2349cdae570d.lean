-- Prove2me | Theorems.hex_6a.hex_e6.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology___add_homology___2349cdae570d
-- name    : P2M_GroundTheory_ProfCoh_LeibnizPairing_homology___add_homology___2349cdae570d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:44.693578+00:00
-- url     : https://prove2.me/theorems/6ae6a194-3e61-4ee1-b78d-70592e1b83b6
-- title:
--   P2 M Ground Theory Prof Coh Leibniz Pairing homology   add homology   2349cdae570d: P2 M Ground Theory Prof Coh Leibniz Pairing homology   add homology   2349cdae570d
-- statement:
--   The P2 M Ground Theory Prof Coh Leibniz Pairing homology   add homology   2349cdae570d construction uses the P2 M Ground Theory Prof Coh Leibniz Pairing homology   add homology   2349cdae570d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/Pairing.lean#L178-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/Pairing.lean#L178-L206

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
variable (μ : LeibnizPairing SM.X₂ SN.X₂ P) (μ₁ : LeibnizPairing SM.X₁ SN.X₃ P)
  (μ₃ : LeibnizPairing SM.X₃ SN.X₁ P)

theorem P2M_GroundTheory_ProfCoh_LeibnizPairing_homology___add_homology___2349cdae570d
    (h₁₂ : ∀ {r s n : ℕ} (h : r + s = n) (x : SM.X₁.X r) (y : SN.X₂.X s),
      μ.μ h ((SM.f.f r).hom x) y = μ₁.μ h x ((SN.g.f s).hom y))
    (h₂₃ : ∀ {r s n : ℕ} (h : r + s = n) (x : SM.X₂.X r) (y : SN.X₁.X s),
      μ.μ h x ((SN.f.f s).hom y) = μ₃.μ h ((SM.g.f r).hom x) y)
    (hSM : SM.ShortExact) (hSN : SN.ShortExact) {r s n : ℕ} (h₁ : r + 1 + s = n + 1)
    (h₃ : r + (s + 1) = n + 1) (x : SM.X₃.homology r) (y : SN.X₃.homology s) :
    μ₁.homology h₁ (hSM.δ r (r + 1) rfl x) y +
      (-1 : k) ^ r • μ₃.homology h₃ x (hSN.δ s (s + 1) rfl y) = 0 := by sorry

alias «GroundTheory».«ProfCoh».«LeibnizPairing».«homology_δ_add_homology_δ» := P2M_GroundTheory_ProfCoh_LeibnizPairing_homology___add_homology___2349cdae570d
