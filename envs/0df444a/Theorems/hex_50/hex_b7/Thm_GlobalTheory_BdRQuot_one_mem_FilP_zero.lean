-- Prove2me | Theorems.hex_50.hex_b7.Thm_GlobalTheory_BdRQuot_one_mem_FilP_zero
-- name    : GlobalTheory.BdRQuot.one_mem_FilP_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:34:17.453708+00:00
-- url     : https://prove2.me/theorems/50b7effc-0a61-51a9-b943-04e4cae50bb6
-- title:
--   Bd RQuot: one mem Fil P zero
-- statement:
--   The Bd RQuot construction uses the one mem Fil P zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamFilQuotientXiPowerAinf.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamFilQuotientXiPowerAinf.lean#L39-L41

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BdRQuot
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.BdRQuot.one_mem_FilP_zero : (1 : Per.BdRp l) ∈ Per.FilP l 0 := by sorry
