-- Prove2me | Theorems.hex_8c.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellMon_mono_db6bb9ec07e6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellMon_mono_db6bb9ec07e6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:17:37.384469+00:00
-- url     : https://prove2.me/theorems/8c7cd3e6-8081-52f9-9da5-89e46da07e1e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated cell Mon mono db6bb9ec07e6: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated cell Mon mono db6bb9ec07e6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated cell Mon mono db6bb9ec07e6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated cell Mon mono db6bb9ec07e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L121-L124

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellMon_mono_db6bb9ec07e6 {J I : ∀ k, Finset (ι k)} (h : ∀ k, J k ⊆ I k) : KH.cellMon S J ≤ KH.cellMon S I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenTwistGenerated».«cellMon_mono» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellMon_mono_db6bb9ec07e6
