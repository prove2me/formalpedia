-- Prove2me | Theorems.hex_d9.hex_66.Thm_GlobalTheory_LTOmega_core
-- name    : GlobalTheory.LTOmega.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:06.234838+00:00
-- url     : https://prove2.me/theorems/d966d776-042c-597c-a3b3-7b4da994f9c0
-- title:
--   LTOmega: core
-- statement:
--   The LTOmega construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodGaloisExpansion.lean#L215-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodGaloisExpansion.lean#L215-L265

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_ed.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansion
import Theorems.hex_40.hex_a8.Thm_GlobalTheory_AcrisK_Ev_gal
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_AcrisK_Ev_subst
import Theorems.hex_36.hex_c9.Thm_GlobalTheory_DiscEval_IsEval_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTOmega
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Prism GlobalTheory.AinfK GlobalTheory.LTTilt GlobalTheory.PZ GlobalTheory.Per.AinfComplete
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {π : ↥(OL K)}

theorem GlobalTheory.LTOmega.core (hπ : Irreducible π) {v : ℕ → OC l} (h0 : v 0 = 0) (h1 : v 1 ≠ 0)
    (hv : ∀ n, intToOC K π * v (n + 1) + v (n + 1) ^ l ^ fK K = v n) :
    ∃ ω : AK K, ω ≠ 0 ∧ thetaK K ω = 0 ∧ frobq K ω = inO K π * ω + ω ^ l ^ fK K ∧
      ∀ (g : ↥(GK K)) (φ : PowerSeries ↥(OL K)),
        PowerSeries.C π * φ + φ ^ l ^ fK K =
          PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ l ^ fK K : PowerSeries ↥(OL K)) φ →
        (∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i φ) * v n ^ i : OC l) : ℂ_[l]))
          ((Per.σO (g : GQ l) (v n) : OC l) : ℂ_[l])) →
        ∀ n, ω ^ n ∣ gal K g ω - ∑ j ∈ Finset.range n, inO K (PowerSeries.coeff j φ) * ω ^ j := by sorry
