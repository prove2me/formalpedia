-- Prove2me | Theorems.hex_70.hex_af.Thm_GlobalTheory_BranchFormula_splitLast_blockAct_X
-- name    : GlobalTheory.BranchFormula.splitLast_blockAct_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:37:01.800006+00:00
-- url     : https://prove2.me/theorems/70afdf32-b651-5b15-a6df-e7816703d4c8
-- title:
--   Branch Formula: split Last block Act X
-- statement:
--   The Branch Formula construction uses the split Last block Act X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L222-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L222-L239

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable (K : Type) [Field K] (ι : Type) {N n : ℕ} (hN : N = n + 1)

theorem GlobalTheory.BranchFormula.splitLast_blockAct_X (A' : ι → Matrix (Fin N) (Fin N) K)
    (A : ι → Matrix (Fin n) (Fin n) K) (t : ι → K) (h : ∀ τ, IsBlock hN (A' τ) (A τ) (t τ)) (v : ι × Fin N × Fin N) :
    splitLast K ι hN (Formalism.GradedWeylDivisibility.blockAct K A' (X v)) =
      aeval (fun p : ι × Fin n => (C (C (t p.1)) * X p : MvPolynomial (ι × Fin n) (Pol K ι n)))
        (MvPolynomial.map (Formalism.GradedWeylDivisibility.blockAct K (n := n) A).toRingHom (splitLast K ι hN (X v))) := by sorry
