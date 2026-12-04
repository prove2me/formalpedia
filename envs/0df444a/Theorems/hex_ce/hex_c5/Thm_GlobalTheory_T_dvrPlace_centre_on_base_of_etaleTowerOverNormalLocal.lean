-- Prove2me | Theorems.hex_ce.hex_c5.Thm_GlobalTheory_T_dvrPlace_centre_on_base_of_etaleTowerOverNormalLocal
-- name    : GlobalTheory.T.dvrPlace_centre_on_base_of_etaleTowerOverNormalLocal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:31:45.875573+00:00
-- url     : https://prove2.me/theorems/cec5b771-e485-5671-b760-028ce17b3797
-- title:
--   T: dvr Place centre on base of etale Tower Over Normal Local
-- statement:
--   The T construction uses the dvr Place centre on base of etale Tower Over Normal Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceCentreOnBaseOfEtaleTowerOverNormalLocalStatement.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceCentreOnBaseOfEtaleTowerOverNormalLocalStatement.lean#L12-L17

import Mathlib
import Definitions.hex_e2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceCentreOnBaseOfEtaleTowerOverNormalLocal
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_19.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceCentreOnBaseOfEtaleTowerOverNormalLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dvrPlace_centre_on_base_of_etaleTowerOverNormalLocal : ∀ {K L : Type} [Field K] [Field L] (cK : ℂ →+* K) (cL : ℂ →+* L) (r : ℕ) (R : Subring K) (T : Subring L)
    (ι : R →+* T) (ψ : T →+* R) (τ : Fin r → T) (P : Place cL),
  IsEtTower cK R cL T ι ψ τ → P.IsPrimeOf T →
  (∀ g : R, g ≠ 0 → P.ord (ι g : L) = 0) ∨
  ∃ P0 : Place cK, P0.IsPrimeOf R ∧ ∀ g : R, g ≠ 0 → (P0.ord (g : K) = 0 ↔ P.ord (ι g : L) = 0) := by sorry
