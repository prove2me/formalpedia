-- Prove2me | Theorems.hex_68.hex_3c.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_row_comm
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.row_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:07:17.67886+00:00
-- url     : https://prove2.me/theorems/683cd5f0-edf9-5f0d-9e9e-ab9f44acaaec
-- title:
--   Word Ind Pf: row comm
-- statement:
--   The Word Ind Pf construction uses the row comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/DzFamilySmooth.lean#L110-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/DzFamilySmooth.lean#L110-L126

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.row_comm {A : (Matrix (Fin j) (Fin j) ℂ → E) →ₗ[ℂ] (Matrix (Fin j) (Fin j) ℂ → E)} (hA : ParamComm A)
    (κ : ℂ) (pl : Bool) (Y : ℂ) {U : Set (ℂ × (Fin j → Fin j → ℂ))} (hU : IsOpen U)
    (hUd : U ⊆ {q | (Matrix.of q.2).det ≠ 0}) {Fa Fb : ℂ → Matrix (Fin j) (Fin j) ℂ → E}
    (ha : ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) => Fa q.1 (Matrix.of q.2)) U) (s : Fin 2)
    {q : ℂ × (Fin j → Fin j → ℂ)} (hq : q ∈ U) :
    A (fun Z => row κ pl Y (fun τ => Fa τ Z) (fun τ => Fb τ Z) s q.1) (Matrix.of q.2) =
      row κ pl Y (fun τ => A (Fa τ) (Matrix.of q.2)) (fun τ => A (Fb τ) (Matrix.of q.2)) s q.1 := by sorry
