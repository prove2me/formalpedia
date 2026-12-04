-- Prove2me | Theorems.hex_9f.hex_f1.Thm_GlobalTheory_NL_SatPhiSpan_natCast_pow_mul_eq_zero
-- name    : GlobalTheory.NL.SatPhiSpan.natCast_pow_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:34:04.060746+00:00
-- url     : https://prove2.me/theorems/9ff1a64f-08b6-5184-a7f5-d95999689f3a
-- title:
--   Sat Phi Span: nat Cast pow mul eq zero
-- statement:
--   The Sat Phi Span construction uses the nat Cast pow mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationQPowerMemFrobeniusSpan.lean#L267-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationQPowerMemFrobeniusSpan.lean#L267-L284

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_aa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationQPowerMemFrobeniusSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.SatPhiSpan
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.Coker

theorem GlobalTheory.NL.SatPhiSpan.natCast_pow_mul_eq_zero {l : ℕ} [Fact l.Prime] {LL : FinExt l} {n : ℕ} (k : ℕ)
    (a : LetA ↥(OL LL) n) (h : ((l : ℕ) : LetA ↥(OL LL) n) ^ k * a = 0) : a = 0 := by sorry
