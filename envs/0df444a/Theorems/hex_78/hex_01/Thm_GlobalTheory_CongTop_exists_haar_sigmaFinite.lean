-- Prove2me | Theorems.hex_78.hex_01.Thm_GlobalTheory_CongTop_exists_haar_sigmaFinite
-- name    : GlobalTheory.CongTop.exists_haar_sigmaFinite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:32:30.283173+00:00
-- url     : https://prove2.me/theorems/7801a06b-ebad-5610-9371-ce87281213a4
-- title:
--   Cong Top: exists haar sigma Finite
-- statement:
--   The Cong Top construction uses the exists haar sigma Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSigmaFiniteHaarFiniteAdelicUnitary.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSigmaFiniteHaarFiniteAdelicUnitary.lean#L10-L14

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_29.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSigmaFiniteHaarFiniteAdelicUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CongTop

theorem GlobalTheory.CongTop.exists_haar_sigmaFinite :
    ∀ (I : AutInst), ∃ μf : Measure I.Gf, μf.IsHaarMeasure ∧ SigmaFinite μf := by sorry
