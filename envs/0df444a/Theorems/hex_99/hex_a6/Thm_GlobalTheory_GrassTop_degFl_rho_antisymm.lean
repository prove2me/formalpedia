-- Prove2me | Theorems.hex_99.hex_a6.Thm_GlobalTheory_GrassTop_degFl_rho_antisymm
-- name    : GlobalTheory.GrassTop.degFl_rho_antisymm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:07:28.845326+00:00
-- url     : https://prove2.me/theorems/99a68cff-f88f-5ccb-bc21-f99ec03cf868
-- title:
--   Grass Top: deg Fl rho antisymm
-- statement:
--   The Grass Top construction uses the deg Fl rho antisymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannProductIntegralEqFlagDegreeWeight.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannProductIntegralEqFlagDegreeWeight.lean#L14-L35

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_bc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegFlFlagMapRenamePerm
import Definitions.hex_c6.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernRootSubstitutionWeightLineBundleEqLinRoot
import Definitions.hex_68.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqFlagDegreeWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
open GlobalTheory GlobalTheory.GrassTop
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.GrassTop.degFl_rho_antisymm (H : Host E) (Dw : Datum H) (Q : MvPolynomial (Root Dw.mult) ℝ) :
    Formalism.DegreeFormula.degFl (GlobalTheory.AllWt.Psi H) (Dw.p + Dw.q) (rho H Dw (antisymm Q)) =
      (∏ τ, ((Dw.mult τ).factorial : ℝ)) * Formalism.DegreeFormula.degFl (GlobalTheory.AllWt.Psi H) (Dw.p + Dw.q) (rho H Dw Q) := by sorry
