-- Prove2me | Theorems.hex_9f.hex_07.Thm_P2M_GlobalTheory_WachPlace_wach____eq_e53f3fff14af
-- name    : P2M_GlobalTheory_WachPlace_wach____eq_e53f3fff14af
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:45:37.16121+00:00
-- url     : https://prove2.me/theorems/9f07c3a1-ef8e-5cae-9eb2-12bb1b79e4d0
-- title:
--   P2 M Global Theory Wach Place wach    eq e53f3fff14af: P2 M Global Theory Wach Place wach    eq e53f3fff14af
-- statement:
--   The P2 M Global Theory Wach Place wach    eq e53f3fff14af construction uses the P2 M Global Theory Wach Place wach    eq e53f3fff14af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WachRingFactsUnramifiedLevelOne.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WachRingFactsUnramifiedLevelOne.lean#L47-L49

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapPadicIntFinExtInjective
import Definitions.hex_b4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiOntoOfUnramified
import Definitions.hex_db.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfAlgHomEqMul
import Definitions.hex_e2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardTorsionMulFinrank
import Definitions.hex_b0.hex_2f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeightDescentMinors
import Definitions.hex_1d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open GlobalTheory GlobalTheory.WachPlace
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {K LL : FinExt l} {n : ℕ}
  (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) n)

theorem P2M_GlobalTheory_WachPlace_wach____eq_e53f3fff14af (a : (↥(OL LL))⟦X⟧) : W.φ₀ a = phi l ↥(OL LL) a := by sorry

alias «GlobalTheory».«WachPlace».«wach_φ₀_eq» := P2M_GlobalTheory_WachPlace_wach____eq_e53f3fff14af
