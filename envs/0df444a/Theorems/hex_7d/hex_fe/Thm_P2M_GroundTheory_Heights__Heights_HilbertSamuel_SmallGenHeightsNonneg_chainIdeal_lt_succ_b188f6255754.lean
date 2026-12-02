-- Prove2me | Theorems.hex_7d.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_chainIdeal_lt_succ_b188f6255754
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_chainIdeal_lt_succ_b188f6255754
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:15:34.153548+00:00
-- url     : https://prove2.me/theorems/7dfef9f0-8219-5519-959f-a7bee0927f67
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg chain Ideal lt succ b188f6255754: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg chain Ideal lt
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg chain Ideal lt succ b188f6255754 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg chain Ideal lt succ b188f6255754 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean#L168-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean#L168-L172

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_chainIdeal_lt_succ_b188f6255754 {V : Ideal (MRing ι)} (hV : IsMultiProjPrime V) (hh : IsHorizontal V) {j : ℕ}
    (hj : j ≤ Fintype.card K) : chainIdeal V j < chainIdeal V (j + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenHeightsNonneg».«chainIdeal_lt_succ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_chainIdeal_lt_succ_b188f6255754
