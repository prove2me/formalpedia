-- Prove2me | Theorems.hex_5a.hex_fe.Thm_GlobalTheory_FNExp_up_sub
-- name    : GlobalTheory.FNExp.up_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:58:39.62235+00:00
-- url     : https://prove2.me/theorems/5afe1965-1f46-51b1-961a-3ea83492090d
-- title:
--   FNExp: up sub
-- statement:
--   The FNExp construction uses the up sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCuspExpansionAtInfinityProperties.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCuspExpansionAtInfinityProperties.lean#L20-L20

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasCommonExponentDenominatorRingOperationsStatement
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasQExpansionSumAboveBasicPropertiesStatement
import Definitions.hex_3e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHahnSeriesInvConvergesStatement
import Definitions.hex_36.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasQExpansionSumAboveMulStatement
import Definitions.hex_fb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesEqOfQExpansionSumAboveEventuallyEqStatement
import Definitions.hex_87.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneEqZeroOfVanishAboveImStatement
import Definitions.hex_c9.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspExpansionAtInfinityProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FNExp

theorem GlobalTheory.FNExp.up_sub (f f' : ℍ → ℂ) : up (f - f') = up f - up f' := by sorry
