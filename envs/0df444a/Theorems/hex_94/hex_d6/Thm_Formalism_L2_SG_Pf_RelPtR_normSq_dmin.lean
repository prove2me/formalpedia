-- Prove2me | Theorems.hex_94.hex_d6.Thm_Formalism_L2_SG_Pf_RelPtR_normSq_dmin
-- name    : Formalism.L2.SG.Pf.RelPtR.normSq_dmin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:43:10.998181+00:00
-- url     : https://prove2.me/theorems/94d64f10-c14b-51e8-969f-2d2542436f63
-- title:
--   Rel Pt R: norm Sq dmin
-- statement:
--   The Rel Pt R construction uses the norm Sq dmin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RelPtR.lean#L85-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RelPtR.lean#L85-L99

import Mathlib
import Definitions.hex_28.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOfR
import Definitions.hex_95.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RelPtR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelPtR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)
variable (u u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.RelPtR.normSq_dmin (z z' : Fin (2 * D.R.rS + D.R.k + 1) → ℂ)
    (g : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ) (l : Fin (D.R.rS + 2)) :
    Complex.normSq (Formalism.QuantumDeterminants.Dmin D.R.k D.R.rS z z' g l) =
      Complex.normSq (((ZhatO D.R.k D.R.rS z z' g).submatrix (Fin.castLE (Nat.le_of_lt_succ l.isLt))
        (Fin.castLE (Nat.le_of_lt_succ l.isLt))).det) := by sorry
