-- Prove2me | Theorems.hex_7b.hex_74.Thm_P2M_GlobalTheory_FibVan_integral_sum__618b15fbac42
-- name    : P2M_GlobalTheory_FibVan_integral_sum__618b15fbac42
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:39:27.570625+00:00
-- url     : https://prove2.me/theorems/7b74d4de-522a-533b-9cf6-284436b7ef46
-- title:
--   P2 M Global Theory Fib Van integral sum  618b15fbac42: P2 M Global Theory Fib Van integral sum  618b15fbac42
-- statement:
--   The P2 M Global Theory Fib Van integral sum  618b15fbac42 construction uses the P2 M Global Theory Fib Van integral sum  618b15fbac42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullSecond.lean#L152-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullSecond.lean#L152-L159

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_65.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifferenceStatement
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullSecond
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FibVan
variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ} (A : HolAtlas M n)

theorem P2M_GlobalTheory_FibVan_integral_sum__618b15fbac42 {ι : Type} (s : Finset ι) (f : ι → A.Fld) (hf : ∀ i ∈ s, A.IsForm (f i)) :
    A.integral (∑ i ∈ s, f i) = ∑ i ∈ s, A.integral (f i) := by sorry

alias «GlobalTheory».«FibVan».«integral_sum'» := P2M_GlobalTheory_FibVan_integral_sum__618b15fbac42
