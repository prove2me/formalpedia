-- Prove2me | Theorems.hex_a3.hex_92.Thm_GlobalTheory_ChowIncl_linSubst_incl_eq_rename
-- name    : GlobalTheory.ChowIncl.linSubst_incl_eq_rename
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:43:26.801488+00:00
-- url     : https://prove2.me/theorems/a392d9d0-3d1d-53c8-bcf3-7df347400a59
-- title:
--   Chow Incl: lin Subst incl eq rename
-- statement:
--   The Chow Incl construction uses the lin Subst incl eq rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormCoordinateSubstitution.lean#L53-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormCoordinateSubstitution.lean#L53-L70

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_49.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormCoordinateSubstitution
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChowIncl
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt
variable {K : Type} [Field K] {N n : ℕ}

theorem GlobalTheory.ChowIncl.linSubst_incl_eq_rename {B : ℕ} (h : N ≤ n) (f : MvPolynomial (Fin B × Fin N) K) :
    linSubst (Matrix.of fun (j : Fin N) (k : Fin n) => if (j : ℕ) = (k : ℕ) then (1 : K) else 0) f =
      rename (fun p : Fin B × Fin N => (p.1, Fin.castLE h p.2)) f := by sorry
