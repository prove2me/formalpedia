-- Prove2me | Theorems.hex_6f.hex_52.Thm_P2M_GlobalTheory_FieldPair_isAlgebraic_range_eval_Hom_of_isEtTower_17fb089b4d1a
-- name    : P2M_GlobalTheory_FieldPair_isAlgebraic_range_eval_Hom_of_isEtTower_17fb089b4d1a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:53:42.25748+00:00
-- url     : https://prove2.me/theorems/6f5292b8-64e8-599d-8772-13ebc777de36
-- title:
--   P2 M Global Theory Field Pair is Algebraic range eval Hom of is Et Tower 17fb089b4d1a: P2 M Global Theory Field Pair is Algebraic range eval Hom of is Et Tower 17fb089b4d1a
-- statement:
--   The P2 M Global Theory Field Pair is Algebraic range eval Hom of is Et Tower 17fb089b4d1a construction uses the P2 M Global Theory Field Pair is Algebraic range eval Hom of is Et Tower 17fb089b4d1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgebraicOverMvPolynomialRangeEtaleTower.lean#L16-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgebraicOverMvPolynomialRangeEtaleTower.lean#L16-L70

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_40.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOverMvPolynomialRangeEtaleTower
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair

theorem P2M_GlobalTheory_FieldPair_isAlgebraic_range_eval_Hom_of_isEtTower_17fb089b4d1a : ∀ {K L : Type} [Field K] [Field L] (cK : ℂ →+* K) (cL : ℂ →+* L) (r : ℕ) (R : Subring K) (T : Subring L)
    (ι : R →+* T) (ψ : T →+* R) (τ : Fin r → T),
  IsEtTower cK R cL T ι ψ τ → Function.Injective (MvPolynomial.eval₂Hom ι τ) →
  ∀ z : L, IsAlgebraic (T.subtype.comp (MvPolynomial.eval₂Hom ι τ)).range z := by sorry

alias «GlobalTheory».«FieldPair».«isAlgebraic_range_eval₂Hom_of_isEtTower» := P2M_GlobalTheory_FieldPair_isAlgebraic_range_eval_Hom_of_isEtTower_17fb089b4d1a
