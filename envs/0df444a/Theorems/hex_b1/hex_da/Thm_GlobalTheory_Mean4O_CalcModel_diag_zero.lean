-- Prove2me | Theorems.hex_b1.hex_da.Thm_GlobalTheory_Mean4O_CalcModel_diag_zero
-- name    : GlobalTheory.Mean4O.CalcModel.diag_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:40:04.62275+00:00
-- url     : https://prove2.me/theorems/b1da59cc-806e-50a6-872c-89df98f4021d
-- title:
--   Calc Model: diag zero
-- statement:
--   The Calc Model construction uses the diag zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCalcNumOn.lean#L73-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCalcNumOn.lean#L73-L85

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_cd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCalcNumOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory GlobalTheory.ArInt GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CalcModel

theorem GlobalTheory.Mean4O.CalcModel.diag_zero {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin (e + 1) => Option ι → ℝ) ℝ)
    (hs : ∀ (v : Fin (e + 1) → Option ι → ℝ) (ρ : Equiv.Perm (Fin (e + 1))), F (v ∘ ρ) = F v)
    (h0 : ∀ n : Option ι → ℤ, n none = 0 → F (fun _ j => (n j : ℝ)) = 0)
    (h1 : ∀ n : Option ι → ℤ, F (Fin.cons (Pi.single none 1) fun _ j => (n j : ℝ)) = 0) (a : Option ι → ℝ) :
    F (fun _ => a) = 0 := by sorry
