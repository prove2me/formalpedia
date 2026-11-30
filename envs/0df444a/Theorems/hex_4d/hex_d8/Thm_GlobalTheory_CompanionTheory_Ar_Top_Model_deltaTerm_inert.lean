-- Prove2me | Theorems.hex_4d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_deltaTerm_inert
-- name    : GlobalTheory.CompanionTheory.Ar.Top.Model.deltaTerm_inert
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:51:59.86019+00:00
-- url     : https://prove2.me/theorems/4dd88e8e-ad2b-49c0-a8dc-55766d1fe4a4
-- title:
--   Model: delta Term inert
-- statement:
--   The Model construction uses the delta Term inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/DegreeTautologicalLineProjectiveLine.lean#L134-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/DegreeTautologicalLineProjectiveLine.lean#L134-L163

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.Model
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.Model.deltaTerm_inert {j p : ℕ} (hj : j ≤ N) (hp : 2 ≤ p) (τ : Ψ) (fr : ℕ → Ψ) (Q : RP Ψ N) :
    deltaTerm j p τ (fun n => if Even n then Sum.inr (fr n) else Sum.inl (fr n)) 1 Q =
      Real.log p * (((N : ℝ) - 2 * j) * p / ((p : ℝ) ^ 2 - 1)) * degFl Q := by sorry
