-- Prove2me | Theorems.hex_cd.hex_16.Thm_GlobalTheory_T_weightSection_eq_zero_of_vanishing_finite_extensions
-- name    : GlobalTheory.T.weightSection_eq_zero_of_vanishing_finite_extensions
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:42:44.226178+00:00
-- url     : https://prove2.me/theorems/cd16cf9b-02f9-54e4-b3c2-b7e2b35f7c80
-- title:
--   T: weight Section eq zero of vanishing finite extensions
-- statement:
--   The T construction uses the weight Section eq zero of vanishing finite extensions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeightSectionEqZeroOfVanishingFiniteExtensionsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeightSectionEqZeroOfVanishingFiniteExtensionsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightSectionEqZeroOfVanishingFiniteExtensions
import Mathlib
import Definitions.hex_fe.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EvLawsGenFrNonemptyComp
import Definitions.hex_51.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SectionEqZeroOfGenericFramedPointValues
import Definitions.hex_95.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightSectionEqZeroOfVanishingFiniteExtensionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weightSection_eq_zero_of_vanishing_finite_extensions : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (h : Rul Xo c), h ∈ sec Xo c a n → (∀ (L : Type) [Field L] [Algebra c.F L] [FiniteDimensional c.F L] (y : FrPt Xo c L), evR Xo c h y = 0) → h = 0 := by sorry
