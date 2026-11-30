-- Prove2me | Theorems.hex_b3.hex_6a.Thm_Formalism_MainNotions_CrystallineLiftingInputs_LemmaG_E
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.LemmaG_E
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:53:39.55852+00:00
-- url     : https://prove2.me/theorems/b36a7da7-4e4d-54f0-9057-613545532b43
-- title:
--   Crystalline Lifting Inputs: Lemma G E
-- statement:
--   The Crystalline Lifting Inputs construction uses the Lemma G E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L466-L489
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L466-L489

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.CrystallineLiftingInputs.LemmaG_E (l : ℕ) [Fact l.Prime] (R : Type) [CommRing R] [IsDomain R] (c : ℤ → R)
    (hc : ∀ j j' : ℤ, j ≠ j' → Associated (c j - c j') ((l : R) ^ padicValInt l (j - j')))
    (h η S b : ℕ) (hb : 2 * Formalism.MainNotions.RamifiedCoefficientChains.aR l (h + η) + (η : ℝ) + 1 ≤ (b : ℝ)) (hbh : b + S ≤ h)
    (S₂ : Finset ℤ)
    (hS₂ : S₂ ⊆ Finset.Icc ((b : ℤ) + 1) ((b : ℤ) + S + ⌊Formalism.MainNotions.RamifiedCoefficientChains.aR l (h + η)⌋₊) ∪
      Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + ⌊Formalism.MainNotions.RamifiedCoefficientChains.aR l (h + η)⌋₊)) :
    ∃ E : ℕ, (E : ℝ) ≤ (3 * Formalism.MainNotions.RamifiedCoefficientChains.aR l (h + η) + S + 2 * η) / ((l : ℝ) - 1) +
        3 * Formalism.MainNotions.RamifiedCoefficientChains.lam l (h + η) ∧
      Polynomial.C ((l : R) ^ E) ∈
        Ideal.span ({∏ j ∈ Finset.Icc ((b : ℤ) - ⌊Formalism.MainNotions.RamifiedCoefficientChains.aR l (h + η)⌋₊ + 1) (b : ℤ),
            (Polynomial.X - Polynomial.C (c j)),
          ∏ j ∈ S₂, (Polynomial.X - Polynomial.C (c j))} : Set (Polynomial R)) := by sorry
