-- Prove2me | Theorems.hex_8a.hex_c2.Thm_GlobalTheory_CompanionTheory_ThetaAdm_exists_thetaSum_ne_zero
-- name    : GlobalTheory.CompanionTheory.ThetaAdm.exists_thetaSum_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:25:13.573872+00:00
-- url     : https://prove2.me/theorems/8ac2ea1b-f631-5918-aca6-40119332022d
-- title:
--   Theta Adm: exists theta Sum ne zero
-- statement:
--   The Theta Adm construction uses the exists theta Sum ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaSumAdmissibility.lean#L136-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaSumAdmissibility.lean#L136-L161

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct SchwartzMap nonZeroDivisors Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaAdm
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
open GroundTheory.Global

theorem GlobalTheory.CompanionTheory.ThetaAdm.exists_thetaSum_ne_zero : ∃ Φ ∈ schA F κ, thetaSum F Φ ≠ 0 := by sorry
