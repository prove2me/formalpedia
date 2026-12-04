-- Prove2me | Theorems.hex_60.hex_76.Thm_P2M_GlobalTheory_ExpCoord_valAt__comp_b6f8b4894da6
-- name    : P2M_GlobalTheory_ExpCoord_valAt__comp_b6f8b4894da6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:00:53.329251+00:00
-- url     : https://prove2.me/theorems/60764dc0-720d-53ad-841e-e4fb3b1fd555
-- title:
--   P2 M Global Theory Exp Coord val At  comp b6f8b4894da6: P2 M Global Theory Exp Coord val At  comp b6f8b4894da6
-- statement:
--   The P2 M Global Theory Exp Coord val At  comp b6f8b4894da6 construction uses the P2 M Global Theory Exp Coord val At  comp b6f8b4894da6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValSpMapComp.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValSpMapComp.lean#L25-L35

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_a3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValSpMapComp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.ExpCoord

theorem P2M_GlobalTheory_ExpCoord_valAt__comp_b6f8b4894da6 {X Y : Scheme.{0}} (x : Sp ℂ ⟶ X) (φ : X ⟶ Y) (U : Y.Opens) (f : Γ(Y, U)) :
    valAt' (x ≫ φ) U f = valAt' x (φ ⁻¹ᵁ U) ((φ.appLE U (φ ⁻¹ᵁ U) le_rfl).hom f) := by sorry

alias «GlobalTheory».«ExpCoord».«valAt'_comp» := P2M_GlobalTheory_ExpCoord_valAt__comp_b6f8b4894da6
