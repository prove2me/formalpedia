-- Prove2me | Theorems.hex_77.hex_0d.Thm_GlobalTheory_CxFormStokesBoth_dbar_sum
-- name    : GlobalTheory.CxFormStokesBoth.dbar_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:34:26.078484+00:00
-- url     : https://prove2.me/theorems/770de256-faa3-55ff-b95b-fcb6e697d4de
-- title:
--   Cx Form Stokes Both: dbar sum
-- statement:
--   The Cx Form Stokes Both construction uses the dbar sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDelDbarZero.lean#L30-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDelDbarZero.lean#L30-L46

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_e3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSmoothPartitionUnityHolAtlasStatement
import Definitions.hex_8a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompactStatement
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelChartSupportedMulFormEqZeroStatement
import Definitions.hex_ef.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasDelFinsetSumStatement
import Definitions.hex_ef.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarCutoffMulFormEqZeroLocalStokesStatement
import Definitions.hex_bb.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelDbarZero
import Theorems.hex_f8.hex_67.Thm_GlobalTheory_PeriodSymm_dbar_sum
import Theorems.hex_48.hex_8c.Thm_GlobalTheory_dbar_sum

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
open GlobalTheory GlobalTheory.CxFormStokesBoth
open Set
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.CxFormStokesBoth.dbar_sum {N : ℕ} (α : Fin N → A.Fld) (hα : ∀ j, A.IsForm (α j)) :
    A.dbar (∑ j, α j) = ∑ j, A.dbar (α j) := by sorry
