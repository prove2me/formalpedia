-- Prove2me | Theorems.hex_89.hex_be.Thm_GlobalTheory_Lin_PsiRel_etaChoice
-- name    : GlobalTheory.Lin.PsiRel.etaChoice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:00:04.203856+00:00
-- url     : https://prove2.me/theorems/89beb504-c272-5f7a-bb84-e299fbd1b9e1
-- title:
--   Psi Rel: eta Choice
-- statement:
--   The Psi Rel construction uses the eta Choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ChebyshevPsiProgressionRelativeError.lean#L256-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ChebyshevPsiProgressionRelativeError.lean#L256-L290

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_a4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRpowZerosLeStatement
import Definitions.hex_58.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RepulsionStatement
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaDirichletZerosRightHalfStatement
import Definitions.hex_67.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExceptionalDirichletZeroUniqueZeroFreeRegionStatement
import Definitions.hex_3a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChebyshevPsiProgressionRelativeError
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
open GlobalTheory GlobalTheory.Lin GlobalTheory.Lin.PsiRel

theorem GlobalTheory.Lin.PsiRel.etaChoice (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ c' K R₁ : ℝ, 0 < c' ∧ c' ≤ c / 2 ∧ 1 ≤ K ∧ ∀ δ R : ℝ, 0 < δ → 0 ≤ R → R₁ ≤ R → ∃ a : ℝ, 0 ≤ a ∧
      (a = c ∨ a = d * Real.log (d / δ)) ∧
      Real.exp (-(a * R / 2)) ≤ K * min 1 δ * Real.exp (-(c' * R)) := by sorry
