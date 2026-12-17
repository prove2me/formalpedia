-- Prove2me | Theorems.hex_98.hex_19.Thm_GlobalTheory_VdmFibre_antisym_fibPt
-- name    : GlobalTheory.VdmFibre.antisym_fibPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:16:11.039133+00:00
-- url     : https://prove2.me/theorems/9819c65e-cdb8-5441-8b3a-66f6972fa4fd
-- title:
--   Vdm Fibre: antisym fib Pt
-- statement:
--   The Vdm Fibre construction uses the antisym fib Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L213-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L213-L227

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_21.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegFlLamAPowVdmCl
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.CovTestDR
noncomputable section
open GlobalTheory GlobalTheory.VdmFibre

theorem GlobalTheory.VdmFibre.antisym_fibPt {ι : Type} [Fintype ι] [DecidableEq ι] {N j : ℕ} (h : j ≤ N) :
    ∑ w : ι → Equiv.Perm (Fin j) × Equiv.Perm (Fin (N - j)),
      C (∏ τ, ((Equiv.Perm.sign (w τ).1 : ℤ) : ℝ) * ((Equiv.Perm.sign (w τ).2 : ℤ) : ℝ)) *
        rename (fun x : ι × Fin N => (x.1, blockPerm h (w x.1) x.2)) (fibPt ι N j) =
    ∏ τ : ι, ((∏ a : Fin N, ∏ b : Fin N, if a < b ∧ (b : ℕ) < j then X (τ, b) - X (τ, a) else 1) *
      (∏ a : Fin N, ∏ b : Fin N, if a < b ∧ j ≤ (a : ℕ) then X (τ, b) - X (τ, a) else 1)) := by sorry
