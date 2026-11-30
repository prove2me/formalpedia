-- Prove2me | Theorems.hex_c9.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_homog_unique_4c29840de11b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_homog_unique_4c29840de11b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:54:55.716371+00:00
-- url     : https://prove2.me/theorems/c9bd88ab-05a8-5670-a899-9316b09c5e1b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen homog unique 4c29840de11b: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen homog unique 4c29840de11b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen homog unique 4c29840de11b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen homog unique 4c29840de11b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGen.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGen.lean#L19-L23

import Mathlib
import Definitions.hex_32.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartNakayamaGen
import Definitions.hex_1e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenLocal
import Definitions.hex_02.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGen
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_homog_unique_4c29840de11b {p : MRingOver S ι} {a b : K → ℕ} (ha : IsMultiHomog p a) (hb : IsMultiHomog p b)
    (h0 : p ≠ 0) : a = b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«homog_unique» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_homog_unique_4c29840de11b
