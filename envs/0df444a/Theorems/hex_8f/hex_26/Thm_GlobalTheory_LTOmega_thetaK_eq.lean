-- Prove2me | Theorems.hex_8f.hex_26.Thm_GlobalTheory_LTOmega_thetaK_eq
-- name    : GlobalTheory.LTOmega.thetaK_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:23.359573+00:00
-- url     : https://prove2.me/theorems/8f267a8f-fc34-5211-9f5d-f3faf971a3ac
-- title:
--   LTOmega: theta K eq
-- statement:
--   The LTOmega construction uses the theta K eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodGaloisExpansion.lean#L179-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodGaloisExpansion.lean#L179-L213

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_ed.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansion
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

theorem GlobalTheory.LTOmega.thetaK_eq (hπ : Irreducible π) {v : ℕ → OC l}
    (hv : ∀ n, intToOC K π * v (n + 1) + v (n + 1) ^ l ^ fK K = v n) {ω : AK K}
    (hx : IsTiltOf (fK K) (intToOC K π) (red K ω) v) (hω : frobq K ω = inO K π * ω + ω ^ l ^ fK K) :
    thetaK K ω = v 0 := by sorry
