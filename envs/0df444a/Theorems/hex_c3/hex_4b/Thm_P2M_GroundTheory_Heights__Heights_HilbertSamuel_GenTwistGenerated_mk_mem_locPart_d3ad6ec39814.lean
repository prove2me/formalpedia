-- Prove2me | Theorems.hex_c3.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mk_mem_locPart_d3ad6ec39814
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mk_mem_locPart_d3ad6ec39814
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:17:37.86349+00:00
-- url     : https://prove2.me/theorems/c34b55ed-af78-5568-b9f6-39d6c99f3124
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated mk mem loc Part d3ad6ec39814: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated mk mem loc Part d3ad6ec39814
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated mk mem loc Part d3ad6ec39814 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated mk mem loc Part d3ad6ec39814 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L52-L56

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mk_mem_locPart_d3ad6ec39814 {T : Submonoid (MRingOver S ι)} {c : K → ℤ} (m : MRingOver S ι ⧸ V) (t : T)
    (a : K → ℕ) (ht : IsMultiHomog (t : MRingOver S ι) a)
    (hm : m ∈ KH.quotPart S V (c + fun k => (a k : ℤ))) :
    LocalizedModule.mk m t ∈ KH.locPart ι (KH.quotPart S V) T c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenTwistGenerated».«mk_mem_locPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mk_mem_locPart_d3ad6ec39814
