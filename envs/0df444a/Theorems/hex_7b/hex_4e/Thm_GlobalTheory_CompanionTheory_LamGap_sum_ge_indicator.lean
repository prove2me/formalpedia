-- Prove2me | Theorems.hex_7b.hex_4e.Thm_GlobalTheory_CompanionTheory_LamGap_sum_ge_indicator
-- name    : GlobalTheory.CompanionTheory.LamGap.sum_ge_indicator
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:32:48.469137+00:00
-- url     : https://prove2.me/theorems/7b4ec868-780f-5e0b-ad58-fd1adfca298e
-- title:
--   Lam Gap: sum ge indicator
-- statement:
--   The Lam Gap construction uses the sum ge indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantCoweightAntitonePairingSum.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantCoweightAntitonePairingSum.lean#L19-L26

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_61.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCoweightAntitonePairingSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LamGap

theorem GlobalTheory.CompanionTheory.LamGap.sum_ge_indicator (N m : ℕ) (h : m ≤ N) :
    (∑ i : Fin N, if m ≤ (i : ℕ) then 1 else 0) = N - m := by sorry
