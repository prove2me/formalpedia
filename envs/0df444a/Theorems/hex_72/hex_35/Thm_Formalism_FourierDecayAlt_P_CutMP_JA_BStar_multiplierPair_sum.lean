-- Prove2me | Theorems.hex_72.hex_35.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_multiplierPair_sum
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.BStar.multiplierPair_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:20.858151+00:00
-- url     : https://prove2.me/theorems/72350fc6-a611-5f71-9afb-dc57c3288d7d
-- title:
--   BStar: multiplier Pair sum
-- statement:
--   The BStar construction uses the multiplier Pair sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L94-L99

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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.BStar.multiplierPair_sum {ι : Type} (s : Finset ι) (f fb : ι → (DQ P).R) :
    ∑ i ∈ s, (DQ P).fnP (f i) (fb i) = (DQ P).fnP (∑ i ∈ s, f i) (∑ i ∈ s, fb i) := by sorry
