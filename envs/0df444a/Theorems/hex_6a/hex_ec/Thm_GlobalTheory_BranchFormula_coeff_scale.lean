-- Prove2me | Theorems.hex_6a.hex_ec.Thm_GlobalTheory_BranchFormula_coeff_scale
-- name    : GlobalTheory.BranchFormula.coeff_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:36:46.628917+00:00
-- url     : https://prove2.me/theorems/6aec22c9-585e-5bbe-aa88-dbef5f6055fe
-- title:
--   Branch Formula: coeff scale
-- statement:
--   The Branch Formula construction uses the coeff scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L197-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L197-L212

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

theorem GlobalTheory.BranchFormula.coeff_scale {A : Type} [CommRing A] [Fintype ι] (t : ι → A) (e : ι × Fin n →₀ ℕ) (P : MvPolynomial (ι × Fin n) A) :
    coeff e (aeval (fun p : ι × Fin n => C (t p.1) * X p) P : MvPolynomial (ι × Fin n) A) =
      (∏ p : ι × Fin n, t p.1 ^ e p) * coeff e P := by sorry
