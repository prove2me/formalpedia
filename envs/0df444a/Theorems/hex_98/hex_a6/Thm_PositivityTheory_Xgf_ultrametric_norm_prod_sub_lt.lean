-- Prove2me | Theorems.hex_98.hex_a6.Thm_PositivityTheory_Xgf_ultrametric_norm_prod_sub_lt
-- name    : PositivityTheory.Xgf.ultrametric_norm_prod_sub_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:50:55.3008+00:00
-- url     : https://prove2.me/theorems/98a6b023-c685-4454-a2d3-c1eeac42e328
-- title:
--   Xgf: ultrametric norm prod sub lt
-- statement:
--   The Xgf construction uses the ultrametric norm prod sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/UltrametricNormProdSubLt.lean#L23-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/UltrametricNormProdSubLt.lean#L23-L50

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_c9.hex_69.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_UltrametricNormProdSubLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf
variable {A : Type} [NormedField A] [IsUltrametricDist A]

theorem PositivityTheory.Xgf.ultrametric_norm_prod_sub_lt {ι : Type} (s : Finset ι) (a b : ι → A) {r : ℝ} (hr : 0 < r) (ha : ∀ i ∈ s, ‖a i‖ ≤ r)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ r) (hab : ∀ i ∈ s, ‖a i - b i‖ < r) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ < r ^ s.card := by sorry
