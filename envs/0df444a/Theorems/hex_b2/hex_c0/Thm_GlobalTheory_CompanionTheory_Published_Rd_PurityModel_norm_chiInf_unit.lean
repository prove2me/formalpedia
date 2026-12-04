-- Prove2me | Theorems.hex_b2.hex_c0.Thm_GlobalTheory_CompanionTheory_Published_Rd_PurityModel_norm_chiInf_unit
-- name    : GlobalTheory.CompanionTheory.Published.Rd.PurityModel.norm_chiInf_unit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:07:05.523512+00:00
-- url     : https://prove2.me/theorems/b2c05325-005d-560e-a177-dfb4537915ec
-- title:
--   Purity Model: norm chi Inf unit
-- statement:
--   The Purity Model construction uses the norm chi Inf unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/PublishedGlobalResults/HasInfCharOfIsRegAlg.lean#L57-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/PublishedGlobalResults/HasInfCharOfIsRegAlg.lean#L57-L81

import Mathlib
import Definitions.hex_4b.hex_32.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_RegularAlgebraicPurity
import Definitions.hex_93.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsCohomologicalRankOne_85e334ea0c655683
import Definitions.hex_6a.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEqMulMultOfUnits
import Definitions.hex_f1.hex_fc.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_HasInfCharOfIsRegAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published GlobalTheory.CompanionTheory.Published.Rd GlobalTheory.CompanionTheory.Published.Rd.PurityModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CompanionTheory.Published.Rd.PurityModel.norm_chiInf_unit (χ : HChar E) (θ : (𝓞 E)ˣ) : ‖((chiInf χ (infUnit θ) : ℂˣ) : ℂ)‖ = 1 := by sorry
