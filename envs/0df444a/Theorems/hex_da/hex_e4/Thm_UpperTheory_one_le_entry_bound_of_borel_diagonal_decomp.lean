-- Prove2me | Theorems.hex_da.hex_e4.Thm_UpperTheory_one_le_entry_bound_of_borel_diagonal_decomp
-- name    : UpperTheory.one_le_entry_bound_of_borel_diagonal_decomp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:28:35.491583+00:00
-- url     : https://prove2.me/theorems/dae44ba1-3c47-53cd-90f9-387d746d8364
-- title:
--   Upper Theory: one le entry bound of borel diagonal decomp
-- statement:
--   The Upper Theory construction uses the one le entry bound of borel diagonal decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/OneLeEntryBoundOfBorelDiagonalDecomp.lean#L73-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/OneLeEntryBoundOfBorelDiagonalDecomp.lean#L73-L175

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_d2.hex_ed.Def_Development_AutomorphicArithmetic_AdelicQuotients_OneLeEntryBoundOfBorelDiagonalDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped NumberField.AdeleRing

theorem UpperTheory.one_le_entry_bound_of_borel_diagonal_decomp :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (δ : GL (Fin n) K) (b b' m : AdelicGLn.AdelicGL K n),
          b ∈ (adelicBorel : Subgroup (AdelicGLn.AdelicGL K n)) → b' ∈ (adelicBorel : Subgroup (AdelicGLn.AdelicGL K n)) →
          ∀ (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) (r : ℕ) (ε : ℝ), 0 < ε →
          (∀ i j : Fin n, (i : ℕ) < r → r ≤ (j : ℕ) → ρ j / ρ i ≤ ε) →
          AdelicGLn.diagonal K n δ = b * diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)) * m *
            (diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)))⁻¹ * b' →
          ∀ i j : Fin n, (i : ℕ) < r → r ≤ (j : ℕ) → (δ : Matrix (Fin n) (Fin n) K) j i ≠ 0 →
          1 ≤ ((n : ℝ) ^ 2 * ε) ^ Module.finrank ℚ K * (AutomorphicForm.heightConst K n *
            (AutomorphicForm.height b * AutomorphicForm.height m * AutomorphicForm.height b')) ^ 2 := by sorry
