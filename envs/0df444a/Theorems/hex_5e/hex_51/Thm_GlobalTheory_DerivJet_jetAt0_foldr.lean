-- Prove2me | Theorems.hex_5e.hex_51.Thm_GlobalTheory_DerivJet_jetAt0_foldr
-- name    : GlobalTheory.DerivJet.jetAt0_foldr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:24:45.413238+00:00
-- url     : https://prove2.me/theorems/5e51c58d-c47e-5520-a37c-6d118de40904
-- title:
--   Deriv Jet: jet At0 foldr
-- statement:
--   The Deriv Jet construction uses the jet At0 foldr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffDerivationPolynomialEqJetAt0.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffDerivationPolynomialEqJetAt0.lean#L33-L41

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
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod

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

theorem GlobalTheory.DerivJet.jetAt0_foldr {A ι : Type} (S : A → MvPowerSeries W C) (D : ι → A → A) (c : ι → W → C) (m : ι → ℕ)
    (h : ∀ l, m l ≠ 0 → ∀ G, S (D l G) = ∑ w, c l w • MvPowerSeries.pderiv C w (S G)) (L : List ι)
    (Q : MvPolynomial W C) (G : A) :
    jetAt0 Q (S (L.foldr (fun l g => (D l)^[m l] g) G)) =
      jetAt0 (Q * (L.map fun l => (∑ w, MvPolynomial.C (c l w) * MvPolynomial.X w) ^ m l).prod) (S G) := by sorry
