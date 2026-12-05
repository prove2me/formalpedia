-- Prove2me | Theorems.hex_7c.hex_22.Thm_GlobalTheory_CompanionTheory_GE_Union_isProper_inf
-- name    : GlobalTheory.CompanionTheory.GE.Union.isProper_inf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:48:34.458143+00:00
-- url     : https://prove2.me/theorems/7c22b372-c4e4-5435-bb59-268594ae5669
-- title:
--   Union: is Proper inf
-- statement:
--   The Union construction uses the is Proper inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperInfIdealSheaves.lean#L56-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperInfIdealSheaves.lean#L56-L87

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_ca.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheaves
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Union

theorem GlobalTheory.CompanionTheory.GE.Union.isProper_inf : ∀ {X S : Scheme.{0}} (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f]
    (T₁ T₂ : X.IdealSheafData), IsProper (T₁.subschemeι ≫ f) → IsProper (T₂.subschemeι ≫ f) →
    IsProper ((T₁ ⊓ T₂).subschemeι ≫ f) := by sorry
