-- Prove2me | Theorems.hex_4a.hex_e3.Thm_Formalism_FourierDecayAlt_P_PBE_cut_eq
-- name    : Formalism.FourierDecayAlt.P.PBE.cut_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:31:43.947189+00:00
-- url     : https://prove2.me/theorems/4ae397c7-e061-5d01-a94a-55b5382b4897
-- title:
--   PBE: cut eq
-- statement:
--   The PBE construction uses the cut eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CccoefMono.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CccoefMono.lean#L19-L24

import Definitions.hex_4e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormLevLimit
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.PBE.cut_eq {k r : ℕ} (cut : ℕ → B.Mat k r → ℂ)
    (hcut : ∀ n g, cut n g = ((Real.smoothTransition
      ((4 - ∑ i, ∑ j, Complex.normSq ((((n : ℝ) + 1)⁻¹ • g) i j)) / 3) : ℝ) : ℂ)) (n : ℕ) (g : B.Mat k r) :
    cut n g = 1 - JCx2.pdPsi ((n : ℝ) + 1) g := by sorry
