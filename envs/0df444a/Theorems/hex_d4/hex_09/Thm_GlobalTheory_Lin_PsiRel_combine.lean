-- Prove2me | Theorems.hex_d4.hex_09.Thm_GlobalTheory_Lin_PsiRel_combine
-- name    : GlobalTheory.Lin.PsiRel.combine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:59:50.2343+00:00
-- url     : https://prove2.me/theorems/d4092aed-9525-56eb-8faa-e6a71470aec6
-- title:
--   Psi Rel: combine
-- statement:
--   The Psi Rel construction uses the combine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ChebyshevPsiProgressionRelativeError.lean#L51-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ChebyshevPsiProgressionRelativeError.lean#L51-L81

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_a4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRpowZerosLeStatement
import Definitions.hex_58.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RepulsionStatement
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaDirichletZerosRightHalfStatement
import Definitions.hex_67.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExceptionalDirichletZeroUniqueZeroFreeRegionStatement
import Definitions.hex_3a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChebyshevPsiProgressionRelativeError
import Theorems.hex_f6.hex_89.Thm_GlobalTheory_ExplicitFormulaRight_combine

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

theorem GlobalTheory.Lin.PsiRel.combine (M : ℕ) [NeZero M] (b : ℕ) (hb : Nat.Coprime b M) (u E x : ℝ) (hE : 0 ≤ E)
    (Z e : DirichletCharacter ℂ M → ℂ) (B : DirichletCharacter ℂ M → ℝ)
    (h1 : ∀ χ : DirichletCharacter ℂ M, ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ((Λ n : ℝ) : ℂ) * χ (n : ZMod M)) -
      (if χ = 1 then (u : ℂ) else 0) + Z χ‖ ≤ E)
    (h2 : ∀ χ, ‖Z χ - e χ‖ ≤ B χ)
    (h3 : ∑ χ : DirichletCharacter ℂ M, χ (b : ZMod M)⁻¹ * e χ = (x : ℂ)) :
    |(M.totient : ℝ) * psiAP M b u - (u - x)| ≤ M * E + ∑ χ, B χ := by sorry
