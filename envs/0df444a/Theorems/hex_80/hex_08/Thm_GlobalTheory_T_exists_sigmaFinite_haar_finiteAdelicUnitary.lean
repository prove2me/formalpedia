-- Prove2me | Theorems.hex_80.hex_08.Thm_GlobalTheory_T_exists_sigmaFinite_haar_finiteAdelicUnitary
-- name    : GlobalTheory.T.exists_sigmaFinite_haar_finiteAdelicUnitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:32:50.061441+00:00
-- url     : https://prove2.me/theorems/80089209-75d0-5bc0-9f5d-fbafb2075d3b
-- title:
--   T: exists sigma Finite haar finite Adelic Unitary
-- statement:
--   The T construction uses the exists sigma Finite haar finite Adelic Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSigmaFiniteHaarFiniteAdelicUnitaryStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSigmaFiniteHaarFiniteAdelicUnitaryStatement.lean#L7-L8

import Mathlib
import Definitions.hex_29.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSigmaFiniteHaarFiniteAdelicUnitary
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_e5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSigmaFiniteHaarFiniteAdelicUnitaryStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_sigmaFinite_haar_finiteAdelicUnitary : ∀ (I : AutInst), ∃ μf : Measure I.Gf, μf.IsHaarMeasure ∧ SigmaFinite μf := by sorry
