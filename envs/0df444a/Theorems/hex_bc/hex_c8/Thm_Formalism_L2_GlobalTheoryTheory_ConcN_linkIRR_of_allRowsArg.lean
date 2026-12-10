-- Prove2me | Theorems.hex_bc.hex_c8.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_linkIRR_of_allRowsArg
-- name    : Formalism.L2.GlobalTheoryTheory.ConcN.linkIRR_of_allRowsArg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:19:47.901422+00:00
-- url     : https://prove2.me/theorems/bcc8bedb-d41c-59ed-babd-3ced8c8ec977
-- title:
--   Conc N: link IRR of all Rows Arg
-- statement:
--   The Conc N construction uses the link IRR of all Rows Arg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L659-L666
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L659-L666

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol

theorem Formalism.L2.GlobalTheoryTheory.ConcN.linkIRR_of_allRowsArg (eps Cs c : ℝ) (he : 0 < eps) (he1 : eps ≤ 1) (hc : 0 < c) (Fm : Formalism.MainNotions.FamP eps)
    (A : ∀ x (i : Fm.Ix x), Formalism.MainNotions.ArithmeticCylinders.AllRows (Fm.D x i))
    (h : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      Formalism.MainNotions.ArithmeticCylinders.LabelCountGoodInjective (A x i) ∧ CountAllRows (A x i) (epsC c (Fm.D x i).R.r (Fm.D x i).R.f) ∧
      WeightAllRows (A x i) ∧ SizesRec (Fm.D x i) x Fm.ez Cs) :
    Formalism.MainNotions.LinkIRR Fm := by sorry
