-- Prove2me | Theorems.hex_96.hex_34.Thm_GlobalTheory_KerConjMean_TopSizes_natW_wtOf_le
-- name    : GlobalTheory.KerConjMean.TopSizes.natW_wtOf_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:42:53.919652+00:00
-- url     : https://prove2.me/theorems/9634af08-c92c-50f2-854f-8ef053939c3b
-- title:
--   Top Sizes: nat W wt Of le
-- statement:
--   The Top Sizes construction uses the nat W wt Of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyParameterSizesTestChoices.lean#L14-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyParameterSizesTestChoices.lean#L14-L43

import Mathlib
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbLLMem
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_dc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterSizeConditionsNumericBounds
import Definitions.hex_28.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteKernelNodeRankLeTotalRank
import Definitions.hex_de.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyParameterSizesTestChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.SumSize GlobalTheory.KerConjMean
open GlobalTheory.SignedHC
open GlobalTheory GlobalTheory.KerConjMean GlobalTheory.KerConjMean.TopSizes

theorem GlobalTheory.KerConjMean.TopSizes.natW_wtOf_le (n : ℕ) (E : Finset ℚ) (lo hi : ℝ) (hM : lo ≤ hi) (hE : ∀ x ∈ E, lo ≤ (x : ℝ) ∧ (x : ℝ) ≤ hi) (a : Fin n) :
    (((wtOf n E).natW a : ℕ) : ℝ) ≤ hi - lo + 1 := by sorry
