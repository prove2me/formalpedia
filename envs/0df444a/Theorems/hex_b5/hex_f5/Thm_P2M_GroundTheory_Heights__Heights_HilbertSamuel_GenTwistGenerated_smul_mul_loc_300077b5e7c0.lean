-- Prove2me | Theorems.hex_b5.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_smul_mul_loc_300077b5e7c0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_smul_mul_loc_300077b5e7c0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:21:16.024462+00:00
-- url     : https://prove2.me/theorems/b5f56c37-d9ff-59ae-816b-ecaa44a32375
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated smul mul loc 300077b5e7c0: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated smul mul loc 300077b5e7c0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated smul mul loc 300077b5e7c0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated smul mul loc 300077b5e7c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L58-L65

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_smul_mul_loc_300077b5e7c0 {T : Submonoid (MRingOver S ι)} (s : S)
    (x y : LocalizedModule T (MRingOver S ι ⧸ V)) : (s • x) * y = s • (x * y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenTwistGenerated».«smul_mul_loc» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_smul_mul_loc_300077b5e7c0
