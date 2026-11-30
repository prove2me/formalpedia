-- Prove2me | Theorems.hex_c4.hex_7d.Thm_Formalism_MainNotions_flipTwoThree_unfold_le
-- name    : Formalism.MainNotions.flipTwoThree.unfold_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:30:32.313239+00:00
-- url     : https://prove2.me/theorems/c47dca67-83c6-57b2-87af-89d733d46805
-- title:
--   flip Two Three: unfold le
-- statement:
--   The flip Two Three construction uses the unfold le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2907-L2950
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2907-L2950

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField MeasureTheory

theorem Formalism.MainNotions.flipTwoThree.unfold_le (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) (T : Torus D i s) (Th : (Gx D i → ℂ) → ℂ)
    (hA : T.Admis Th) (B : ℝ)
    (hB : ∀ u, Summable (fun y : T.La => Real.exp (-Real.pi * Hq D i s (u + (y : Gx D i → ℂ)))) ∧
      ∑' y : T.La, Real.exp (-Real.pi * Hq D i s (u + (y : Gx D i → ℂ))) ≤ B) (z : Gx D i → ℂ) :
    ∫⁻ w, ENNReal.ofReal (dens D i s Th (z + w) * Real.exp (-Real.pi * Hq D i s w)) ∂(dz D i s) ≤
      ENNReal.ofReal (B * T.l2Sq Th) := by sorry
