-- Prove2me | Theorems.hex_94.hex_9c.Thm_GlobalTheory_HCF_expCurve_add
-- name    : GlobalTheory.HCF.expCurve_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:08:29.796222+00:00
-- url     : https://prove2.me/theorems/949c3246-1153-5e51-bbf4-4d526934b975
-- title:
--   HCF: exp Curve add
-- statement:
--   The HCF construction uses the exp Curve add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemExpSolCons.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemExpSolCons.lean#L48-L50

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.HCF
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}

theorem GlobalTheory.HCF.expCurve_add (s t : ℝ) : expCurve E a (s + t) = expCurve E a s * expCurve E a t := by sorry
