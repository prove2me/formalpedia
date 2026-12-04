-- Prove2me | Theorems.hex_cb.hex_34.Thm_GlobalTheory_BoundaryDivisor_exists_reduced_cartierDiv
-- name    : GlobalTheory.BoundaryDivisor.exists_reduced_cartierDiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:22:36.657486+00:00
-- url     : https://prove2.me/theorems/cb34ebca-c668-5732-8ea0-84e38239f14b
-- title:
--   Boundary Divisor: exists reduced cartier Div
-- statement:
--   The Boundary Divisor construction uses the exists reduced cartier Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsReducedCartierDivisorOfSncClosed.lean#L159-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsReducedCartierDivisorOfSncClosed.lean#L159-L289

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_eb.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReducedCartierDivisorOfSncClosed
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
open TopologicalSpace Opposite
open GlobalTheory GlobalTheory.BoundaryDivisor
variable {X : Scheme.{0}}
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open TopologicalSpace Opposite
variable {X : Scheme.{0}}

theorem GlobalTheory.BoundaryDivisor.exists_reduced_cartierDiv :
    ∀ (X Y : Scheme.{0}) [IsIntegral Y] (j : Y ⟶ X) [IsOpenImmersion j]
      (T : TopologicalSpace.Closeds X), _root_.ReciprocityTheory.AnForm.R.FinalTheorems.Snc (Scheme.IdealSheafData.vanishingIdeal T) →
      j (genericPoint Y) ∉ T → ∃ D : _root_.GlobalTheory.Cartier.CartierDiv Y, D.Eff ∧
        (∀ y, y ∈ D.supp ↔ j y ∈ T) ∧
        ∀ (y : Y) (g : Y.functionFieldˣ), D.IsEqn y g →
          ∀ (f : Y.functionField) (n : ℕ), _root_.GlobalTheory.Cartier.RegAt y f →
            _root_.GlobalTheory.Cartier.RegAt y (f ^ n / g) →
              _root_.GlobalTheory.Cartier.RegAt y (f / g) := by sorry
