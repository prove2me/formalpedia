-- Prove2me | Theorems.hex_93.hex_98.Thm_GlobalTheory_CompanionTheory_GE_TwGen_sectionHom_app_comp
-- name    : GlobalTheory.CompanionTheory.GE.TwGen.sectionHom_app_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:58:19.200671+00:00
-- url     : https://prove2.me/theorems/93989896-125c-59df-a28d-f580b925618c
-- title:
--   Tw Gen: section Hom app comp
-- statement:
--   The Tw Gen construction uses the section Hom app comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneratedSubsheafLeOfTwistedSectionMem.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneratedSubsheafLeOfTwistedSectionMem.lean#L12-L17

import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_ba.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeOfTwistedSectionMem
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

theorem GlobalTheory.CompanionTheory.GE.TwGen.sectionHom_app_comp {X : Scheme.{0}} {F G : X.Modules} (φ : F ⟶ G) (s : Γ(F, ⊤)) :
    GlobalTheory.QCoh.sectionHom (φ.app ⊤ s) = GlobalTheory.QCoh.sectionHom s ≫ φ := by sorry
