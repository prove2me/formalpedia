-- Prove2me | Theorems.hex_bf.hex_6c.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_comm_rawBT
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.comm_rawBT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:05:38.45695+00:00
-- url     : https://prove2.me/theorems/bf6cf67e-720a-51de-b0a1-436f2ae4e723
-- title:
--   Word Ind Pf: comm raw BT
-- statement:
--   The Word Ind Pf construction uses the comm raw BT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/DzFamilySmooth.lean#L132-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/DzFamilySmooth.lean#L132-L154

import Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply
import Definitions.hex_77.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_DzFamilySmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {j : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.comm_rawBT {A : (Matrix (Fin j) (Fin j) ℂ → E) →ₗ[ℂ] (Matrix (Fin j) (Fin j) ℂ → E)} (hA : ParamComm A)
    {U : Set (ℂ × (Fin j → Fin j → ℂ))} (hU : IsOpen U) (hUd : U ⊆ {q | (Matrix.of q.2).det ≠ 0})
    (hU0 : U ⊆ {q | q.1 ≠ 0}) (κ : ℂ) (L : List (Wd.Letter ℂ S)) (h : Wd.Ix S → ℂ → Matrix (Fin j) (Fin j) ℂ → E)
    (hs : ∀ b, ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) => h b q.1 (Matrix.of q.2)) U) :
    (∀ e, ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) =>
        rawBT κ L (fun b τ => h b τ (Matrix.of q.2)) e q.1) U) ∧
      ∀ e, ∀ q ∈ U, A (fun Z => rawBT κ L (fun b τ => h b τ Z) e q.1) (Matrix.of q.2) =
        rawBT κ L (fun b τ => A (h b τ) (Matrix.of q.2)) e q.1 := by sorry
