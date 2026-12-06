-- Prove2me | Theorems.hex_86.hex_f1.Thm_PositivityTheory_Tls2_Jfarg_farguesExact_of_hodge
-- name    : PositivityTheory.Tls2.Jfarg.farguesExact_of_hodge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:09:01.547283+00:00
-- url     : https://prove2.me/theorems/86f1a993-1ccf-5cb4-9eb5-c3d63999beac
-- title:
--   Jfarg: fargues Exact of hodge
-- statement:
--   The Jfarg construction uses the fargues Exact of hodge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FarguesExactness/FarguesExactOfPrismatic.lean#L56-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FarguesExactness/FarguesExactOfPrismatic.lean#L56-L107

import Mathlib
import Definitions.hex_10.hex_57.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__FarguesExact_8dfc01677d2de86a
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePairingSandwich
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedInOfIntegers
import Definitions.hex_b3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonneStatement
import Definitions.hex_ad.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupOmegaFiniteFreeAndPSqMemDlogSpanStatement
import Definitions.hex_a9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeAtOfPrismaticDieudonneAt
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169
import Definitions.hex_83.hex_ec.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FarguesExactness_FarguesExactOfPrismatic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct GlobalTheory GlobalTheory.PDivGroup
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Jfarg

theorem PositivityTheory.Tls2.Jfarg.farguesExact_of_hodge (hP : GlobalTheory.Published.PrismaticDieudonneHodge) : GlobalTheory.CompanionTheory.Ar.HT.FarguesExact := by sorry
