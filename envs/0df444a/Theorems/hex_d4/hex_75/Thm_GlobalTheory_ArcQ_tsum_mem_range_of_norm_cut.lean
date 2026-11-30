-- Prove2me | Theorems.hex_d4.hex_75.Thm_GlobalTheory_ArcQ_tsum_mem_range_of_norm_cut
-- name    : GlobalTheory.ArcQ.tsum_mem_range_of_norm_cut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:24:32.470327+00:00
-- url     : https://prove2.me/theorems/d475ca5b-21ef-5e45-a4a8-ab060906a172
-- title:
--   Arc Q: tsum mem range of norm cut
-- statement:
--   The Arc Q construction uses the tsum mem range of norm cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsFactorOfMemRange.lean#L12-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsFactorOfMemRange.lean#L12-L72

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFactorOfMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.ArcQ

theorem GlobalTheory.ArcQ.tsum_mem_range_of_norm_cut (T : CDVR) {K : Type} [NormedField K] [CompleteSpace K] (i' : T.Fr →+* K)
    (hn : ∀ x : T.Fr, ‖i' x‖ ≤ 1 ↔ x ∈ Set.range (algebraMap T.V T.Fr)) (t : T.V)
    (ht : ‖i' (algebraMap T.V T.Fr t)‖ < 1) (a : ℕ → T.V) :
    ∃ L : T.V, i' (algebraMap T.V T.Fr L) =
      ∑' k : ℕ, i' (algebraMap T.V T.Fr (a k)) * i' (algebraMap T.V T.Fr t) ^ k := by sorry
