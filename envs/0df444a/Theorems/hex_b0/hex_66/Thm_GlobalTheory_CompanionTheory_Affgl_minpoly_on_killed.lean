-- Prove2me | Theorems.hex_b0.hex_66.Thm_GlobalTheory_CompanionTheory_Affgl_minpoly_on_killed
-- name    : GlobalTheory.CompanionTheory.Affgl.minpoly_on_killed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:03:23.643021+00:00
-- url     : https://prove2.me/theorems/b0661f66-9c6b-51fa-9cca-2f5bdb36027f
-- title:
--   Affgl: minpoly on killed
-- statement:
--   The Affgl construction uses the minpoly on killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMonicAevalMemOfLeSup.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMonicAevalMemOfLeSup.lean#L58-L61

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_dc.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMonicAevalMemOfLeSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Affgl

theorem GlobalTheory.CompanionTheory.Affgl.minpoly_on_killed : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ),
    ∀ J : Set (Module.End ℂ (Sm E a)), Cofin J → ∀ z ∈ Zalg E a, ∃ p : Polynomial ℂ, p.Monic ∧
      ∀ φ : Sm E a, (∀ j ∈ J, j φ = 0) → Polynomial.aeval z p φ = 0 := by sorry
