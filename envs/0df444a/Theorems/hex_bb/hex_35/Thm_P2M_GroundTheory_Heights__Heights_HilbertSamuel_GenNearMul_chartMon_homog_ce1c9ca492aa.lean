-- Prove2me | Theorems.hex_bb.hex_35.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_chartMon_homog_ce1c9ca492aa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_chartMon_homog_ce1c9ca492aa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:58:30.605164+00:00
-- url     : https://prove2.me/theorems/bb35dc8a-e76f-5513-b4f9-ab54fe19be9f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul chart Mon homog ce1c9ca492aa: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul chart Mon homog ce1c9ca492aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul chart Mon homog ce1c9ca492aa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul chart Mon homog ce1c9ca492aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L261-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L261-L262

import Mathlib
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_c5.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {W : Ideal (MRingOver S ι)}
variable (T : Submonoid (MRingOver S ι))
variable {T}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_chartMon_homog_ce1c9ca492aa (c : ∀ k, ι k) (e : K → ℕ) : IsMultiHomog (chartMon (S := S) c e) e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearMul».«chartMon_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_chartMon_homog_ce1c9ca492aa
