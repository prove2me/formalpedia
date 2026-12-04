-- Prove2me | Theorems.hex_b2.hex_fd.Thm_GlobalTheory_Mean4O_CalcModel_calcOf_num_zero
-- name    : GlobalTheory.Mean4O.CalcModel.calcOf_num_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:39:20.118781+00:00
-- url     : https://prove2.me/theorems/b2fd97f3-57ee-542c-9f9e-49dcd894eb93
-- title:
--   Calc Model: calc Of num zero
-- statement:
--   The Calc Model construction uses the calc Of num zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCalcNumOn.lean#L138-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCalcNumOn.lean#L138-L145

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
open InhabCalc
variable {e : ℕ} {M : Man e} {ι : Type} [Fintype ι] (P : ι → M.Pot) (hP : ∀ i σ, IsPotential (M.A σ) (P i σ))

theorem GlobalTheory.Mean4O.CalcModel.calcOf_num_zero (v : Fin (e + 1) → (ι → ℝ) × smSub M) (hv : ∀ l, (v l).2 = 0) :
    (calcOf M P hP).num v = 0 := by sorry
