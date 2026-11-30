-- Prove2me | Theorems.hex_9f.hex_fe.Thm_GlobalTheory_RowVal_pairing_sum
-- name    : GlobalTheory.RowVal.pairing_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:41:59.38039+00:00
-- url     : https://prove2.me/theorems/9ffe112b-52af-5a8d-8cad-679528a14b3f
-- title:
--   Row Val: pairing sum
-- statement:
--   The Row Val construction uses the pairing sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/SubstOneVariableUncurryEqSubst.lean#L28-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/SubstOneVariableUncurryEqSubst.lean#L28-L84

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_InvariantDerivationsConstantInLogCoordinatesStatement
import Definitions.hex_55.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffDerivationPolynomialEqJetAt0Statement
import Definitions.hex_36.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetAt0ProdSubstDisjointVariablesStatement
import Definitions.hex_3f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdmissibleRowsValueEqRowGaugeStatement
import Definitions.hex_50.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfActionLinearPartStatement
import Definitions.hex_db.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEndStatement
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralGermEqGaugedFormalGroupLawExpIntegralStatement
import Definitions.hex_55.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsOrthogonalAdjointProjectorsPlacePairsStatement
import Definitions.hex_f9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawPairDataStatement
import Definitions.hex_b1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SubstOneVariableUncurryEqSubst
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowVal
open MvPowerSeries

theorem GlobalTheory.RowVal.pairing_sum {R G : Type} [Ring R] [AddCommGroup G] (N : AddSubgroup G) (IE : R → Prop) (H : R → R → G)
    (Adj : R → R → Prop) (h0 : IE 0) (h1 : IE 1) (hadd : ∀ A B, IE A → IE B → IE (A + B))
    (hmul : ∀ A B, IE A → IE B → IE (A * B)) (hz : ∀ A, H A 0 = 0 ∧ H 0 A = 0)
    (hb : ∀ A A' B, IE A → IE A' → IE B → H A B + H A' B - H (A + A') B ∈ N ∧ H B A + H B A' - H B (A + A') ∈ N)
    (hs : ∀ A B, IE A → IE B → H B A - H A B ∈ N)
    (hadj : ∀ M M' A B, Adj M M' → IE A → IE B → H (M * A) B - H A (M' * B) ∈ N)
    {Orb : Type} [Fintype Orb] (M : Orb → Fin 2 → R) (W W' : R) (hM : ∀ o g, IE (M o g)) (hW : IE W) (hW' : IE W')
    (aW : Adj W W') (aM : ∀ o g, Adj (M o g) (M o (1 - g)))
    (orth : ∀ o g o' g', (o, g) ≠ (o', g') → M o g * (W * M o' g') = 0)
    (tr : ∀ o, W * M o 1 + W' * M o 1 = M o 1) :
    ∑ o, H (M o 0) (M o 1) - H (∑ x : Orb × Fin 2, M x.1 x.2) (W * ∑ x : Orb × Fin 2, M x.1 x.2) ∈ N := by sorry
