-- Prove2me | Theorems.hex_52.hex_3c.Thm_GlobalTheory_QuotRightInv_quotInv
-- name    : GlobalTheory.QuotRightInv.quotInv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:41:03.765166+00:00
-- url     : https://prove2.me/theorems/523cb3b0-fcd9-4e32-9367-dbdcbedb2ffc
-- title:
--   Quot Right Inv: quot Inv
-- statement:
--   The Quot Right Inv construction uses the quot Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuotientMeasureRightInvariant.lean#L114-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuotientMeasureRightInvariant.lean#L114-L151

import Mathlib
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedCutoffStatement
import Definitions.hex_e5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureRightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.QuotRightInv
open PI

theorem GlobalTheory.QuotRightInv.quotInv : PI.QuotInv := by sorry
