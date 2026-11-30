-- Prove2me | Theorems.hex_85.hex_ff.Thm_GlobalTheory_DerivJet_jetAt0_iterate
-- name    : GlobalTheory.DerivJet.jetAt0_iterate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:24:37.404802+00:00
-- url     : https://prove2.me/theorems/85ff26b3-d556-55d7-b3a9-466b023313e3
-- title:
--   Deriv Jet: jet At0 iterate
-- statement:
--   The Deriv Jet construction uses the jet At0 iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffDerivationPolynomialEqJetAt0.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffDerivationPolynomialEqJetAt0.lean#L24-L31

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Definitions.hex_13.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffDerivationPolynomialEqJetAt0
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.DerivJet
variable {C : Type} [Field C] {W : Type} [Fintype W]

theorem GlobalTheory.DerivJet.jetAt0_iterate {A : Type} (S : A → MvPowerSeries W C) (D : A → A) (c : W → C) (k : ℕ)
    (h : k ≠ 0 → ∀ G, S (D G) = ∑ w, c w • MvPowerSeries.pderiv C w (S G)) (Q : MvPolynomial W C) (G : A) :
    jetAt0 Q (S (D^[k] G)) = jetAt0 (Q * (∑ w, MvPolynomial.C (c w) * MvPolynomial.X w) ^ k) (S G) := by sorry
