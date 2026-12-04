-- Prove2me | Theorems.hex_5b.hex_03.Thm_Formalism_FourierDecayAlt_P_PBN_glev_row
-- name    : Formalism.FourierDecayAlt.P.PBN.glev_row
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:53:14.547153+00:00
-- url     : https://prove2.me/theorems/5b032c85-0442-5b41-8a8b-3dfd9bfe8c8b
-- title:
--   PBN: glev row
-- statement:
--   The PBN construction uses the glev row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialSideRaising.lean#L35-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialSideRaising.lean#L35-L56

import Definitions.hex_34.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadAATopOfParts
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_55.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialSideRaising
import Theorems.hex_2a.hex_f6.Thm_Formalism_FourierDecayAlt_Q_TInvW_glev_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.PBN.glev_row {g : B.Mat k r} (hg : g ∈ Q.Glev k r (Fin.last r)) (a : Fin r) (p : Fin (2 * r + k + 1)) :
    g (eI k r a) p = if p = eI k r a then 1 else 0 := by sorry
