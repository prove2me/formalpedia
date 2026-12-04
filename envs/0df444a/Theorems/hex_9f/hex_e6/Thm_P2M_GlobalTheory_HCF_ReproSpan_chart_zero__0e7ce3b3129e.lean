-- Prove2me | Theorems.hex_9f.hex_e6.Thm_P2M_GlobalTheory_HCF_ReproSpan_chart_zero__0e7ce3b3129e
-- name    : P2M_GlobalTheory_HCF_ReproSpan_chart_zero__0e7ce3b3129e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:52.274555+00:00
-- url     : https://prove2.me/theorems/9fe6e034-b68d-549b-beba-c063a5eb442a
-- title:
--   P2 M Global Theory HCF Repro Span chart zero  0e7ce3b3129e: P2 M Global Theory HCF Repro Span chart zero  0e7ce3b3129e
-- statement:
--   The P2 M Global Theory HCF Repro Span chart zero  0e7ce3b3129e construction uses the P2 M Global Theory HCF Repro Span chart zero  0e7ce3b3129e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReproducingIdentityExtendsHarishChandraSpan.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReproducingIdentityExtendsHarishChandraSpan.lean#L12-L13

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_dd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReproducingIdentityExtendsHarishChandraSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.ReproSpan
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_GlobalTheory_HCF_ReproSpan_chart_zero__0e7ce3b3129e (g : GA E a) (x : Lie E a) : chart (0 : GA E a → ℂ) g x = 0 := by sorry

alias «GlobalTheory».«HCF».«ReproSpan».«chart_zero'» := P2M_GlobalTheory_HCF_ReproSpan_chart_zero__0e7ce3b3129e
