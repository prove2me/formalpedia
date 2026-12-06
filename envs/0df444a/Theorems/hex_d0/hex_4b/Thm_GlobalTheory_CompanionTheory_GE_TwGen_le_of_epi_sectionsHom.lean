-- Prove2me | Theorems.hex_d0.hex_4b.Thm_GlobalTheory_CompanionTheory_GE_TwGen_le_of_epi_sectionsHom
-- name    : GlobalTheory.CompanionTheory.GE.TwGen.le_of_epi_sectionsHom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:05:09.75767+00:00
-- url     : https://prove2.me/theorems/d04bf764-3a74-52a4-9a4a-b01b2e055c03
-- title:
--   Tw Gen: le of epi sections Hom
-- statement:
--   The Tw Gen construction uses the le of epi sections Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AmpleTwistSectionsGenerateSubsheaf.lean#L13-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AmpleTwistSectionsGenerateSubsheaf.lean#L13-L58

import Mathlib
import Definitions.hex_ba.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeOfTwistedSectionMem
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_3c.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AmpleTwistSectionsGenerateSubsheaf
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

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

theorem GlobalTheory.CompanionTheory.GE.TwGen.le_of_epi_sectionsHom {X : Scheme.{0}} {H : ReciprocityTheory.ChartRestriction.G.Semi.LB X} (hH : H.IsLB)
    {P : X.Modules} (S B : Subobject P) (n : ℤ) {k : ℕ}
    (s : Fin k → Γ(GlobalTheory.twistZ (S : X.Modules) H n, ⊤)) (hs : Epi (GlobalTheory.QCoh.sectionsHom s))
    (hB : ∀ i, genSub hH n ((GlobalTheory.Twist.map (GlobalTheory.lbZPow H n) S.arrow).app ⊤ (s i)) ≤ B) : S ≤ B := by sorry
