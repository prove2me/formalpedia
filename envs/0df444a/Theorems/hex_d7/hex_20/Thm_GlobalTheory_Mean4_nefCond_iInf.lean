-- Prove2me | Theorems.hex_d7.hex_20.Thm_GlobalTheory_Mean4_nefCond_iInf
-- name    : GlobalTheory.Mean4.nefCond_iInf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:44:20.838321+00:00
-- url     : https://prove2.me/theorems/d72016f5-8837-5c10-8f8e-09509a83d515
-- title:
--   Mean4: nef Cond i Inf
-- statement:
--   The Mean4 construction uses the nef Cond i Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GapNonnegOfDominant.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GapNonnegOfDominant.lean#L17-L27

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NewPrimesSetDescription
import Definitions.hex_af.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapNonnegOfDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.nefCond_iInf {D : D7} (Y : ShimX D.what₂.Tau) (B q : ℝ) (hq : B ≤ q) (u : Wt Y) (hu : Dominant Y u)
    (h : NefCond Y B u) : 4 * (D.R.f : ℝ) * supAbs Y u ≤ (q - 2) * (⨅ τ, gap Y u τ) := by sorry
