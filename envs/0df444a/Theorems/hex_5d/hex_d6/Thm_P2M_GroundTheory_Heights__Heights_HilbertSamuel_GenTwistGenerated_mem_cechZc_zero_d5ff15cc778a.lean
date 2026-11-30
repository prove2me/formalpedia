-- Prove2me | Theorems.hex_5d.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mem_cechZc_zero_d5ff15cc778a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mem_cechZc_zero_d5ff15cc778a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:17:38.31506+00:00
-- url     : https://prove2.me/theorems/5dd6a9a1-eab0-561c-bcf1-ee5a3fd7089e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated mem cech Zc zero d5ff15cc778a: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated mem cech Zc zero d5ff15cc77
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated mem cech Zc zero d5ff15cc778a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated mem cech Zc zero d5ff15cc778a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L202-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L202-L205

import Mathlib
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mem_cechZc_zero_d5ff15cc778a {c : K → ℤ} {z : KH.CechC S ι (MRingOver S ι ⧸ V) 0}
    (hz : ∀ J, z J ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S J.1) c)
    (hd : KH.cechD S ι (MRingOver S ι ⧸ V) 0 z = 0) : z ∈ KH.cechZc ι (KH.quotPart S V) c 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenTwistGenerated».«mem_cechZc_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mem_cechZc_zero_d5ff15cc778a
