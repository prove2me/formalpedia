-- Prove2me | Theorems.hex_b1.hex_3c.Thm_GlobalTheory_CompanionTheory_GE_TwGen_le_of_genSub_le
-- name    : GlobalTheory.CompanionTheory.GE.TwGen.le_of_genSub_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:05:00.442383+00:00
-- url     : https://prove2.me/theorems/b13ce475-c247-57d7-b343-4ab6cee1a34a
-- title:
--   Tw Gen: le of gen Sub le
-- statement:
--   The Tw Gen construction uses the le of gen Sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AmpleTwistSectionsGenerateSubsheaf.lean#L60-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AmpleTwistSectionsGenerateSubsheaf.lean#L60-L71

import Mathlib
import Definitions.hex_ba.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeOfTwistedSectionMem
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_3c.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AmpleTwistSectionsGenerateSubsheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen

theorem GlobalTheory.CompanionTheory.GE.TwGen.le_of_genSub_le : ∀ {X : Scheme.{0}} [IsNoetherian X] {H : ReciprocityTheory.ChartRestriction.G.Semi.LB X}
    (hA : GlobalTheory.IsAmpleLB H) {P : X.Modules} (S : Subobject P), IsCoherent (S : X.Modules) →
    ∃ n₀ : ℤ, ∀ n, n₀ ≤ n → ∀ B : Subobject P,
      (∀ b ∈ twSecs H n S, genSub hA.isLB n b ≤ B) → S ≤ B := by sorry
