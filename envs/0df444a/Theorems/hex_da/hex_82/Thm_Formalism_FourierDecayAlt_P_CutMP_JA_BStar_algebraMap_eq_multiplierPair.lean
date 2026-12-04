-- Prove2me | Theorems.hex_da.hex_82.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_algebraMap_eq_multiplierPair
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.BStar.algebraMap_eq_multiplierPair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:11:17.872812+00:00
-- url     : https://prove2.me/theorems/da823ba0-6dbe-5c1e-8aa5-cbedd04aed77
-- title:
--   BStar: algebra Map eq multiplier Pair
-- statement:
--   The BStar construction uses the algebra Map eq multiplier Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L82-L90

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.CutMP.JA.BStar.algebraMap_eq_multiplierPair (c : ℂ) :
    algebraMap ℂ (DQ P).Pr c = (DQ P).fnP (algebraMap ℂ (DQ P).R c) (algebraMap ℂ (DQ P).R (conj c)) := by sorry
