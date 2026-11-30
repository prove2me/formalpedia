-- Prove2me | Theorems.hex_7d.hex_aa.Thm_GlobalTheory_AWFront_sub_full
-- name    : GlobalTheory.AWFront.sub_full
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:14:45.150734+00:00
-- url     : https://prove2.me/theorems/7daa614d-257b-5fea-9fd9-50fe3fb53b34
-- title:
--   AWFront: sub full
-- statement:
--   The AWFront construction uses the sub full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyCupDegreeZeroSupportCochain.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyCupDegreeZeroSupportCochain.lean#L9-L15

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCupDegreeZeroSupportCochain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.AWFront

theorem GlobalTheory.AWFront.sub_full {E : Spc} {N : ℕ} {U : Scheme.{0}} (x : Sx E N U) (h : 0 + N ≤ N) : x.sub 0 N h = x := by sorry
