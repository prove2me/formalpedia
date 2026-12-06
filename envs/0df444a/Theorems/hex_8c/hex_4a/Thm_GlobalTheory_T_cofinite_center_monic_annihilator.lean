-- Prove2me | Theorems.hex_8c.hex_4a.Thm_GlobalTheory_T_cofinite_center_monic_annihilator
-- name    : GlobalTheory.T.cofinite_center_monic_annihilator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:20:31.599903+00:00
-- url     : https://prove2.me/theorems/8c4a7923-14d0-5d29-ad05-d415ffb283d9
-- title:
--   T: cofinite center monic annihilator
-- statement:
--   The T construction uses the cofinite center monic annihilator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CofiniteCenterMonicAnnihilatorStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CofiniteCenterMonicAnnihilatorStatement.lean#L6-L7

import Mathlib
import Definitions.hex_23.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteCenterMonicAnnihilator
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_77.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteCenterMonicAnnihilatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cofinite_center_monic_annihilator : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (J : Set (Module.End ℂ (Sm E n))), Cofin J → ∀ z ∈ Zalg E n, ∃ p : Polynomial ℂ, p.Monic ∧ ∀ φ : Sm E n, (∀ j ∈ J, j φ = 0) → Polynomial.aeval z p φ = 0 := by sorry
