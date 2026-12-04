-- Prove2me | Theorems.hex_d5.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_exists_cutoff
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.exists_cutoff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:09.336258+00:00
-- url     : https://prove2.me/theorems/d58b4caa-f798-52cd-9799-9bc281877898
-- title:
--   SA: exists cutoff
-- statement:
--   The SA construction uses the exists cutoff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L279-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L279-L297

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.exists_cutoff {K : Set (E r)} (hK : IsCompact K) (hKQ : K ⊆ Qset r TT) :
    ∃ (χ : SmQ r TT) (V : Set (E r)), χ ∈ Test r TT ∧ IsOpen V ∧ K ⊆ V ∧
      ∀ q : Qp r TT, q.1 ∈ V → (χ : Qp r TT → ℂ) q = 1 := by sorry
