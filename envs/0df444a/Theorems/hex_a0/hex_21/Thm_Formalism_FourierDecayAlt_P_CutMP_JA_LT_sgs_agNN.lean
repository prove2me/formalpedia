-- Prove2me | Theorems.hex_a0.hex_21.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_LT_sgs_agNN
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.LT.sgs_agNN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:13.590728+00:00
-- url     : https://prove2.me/theorems/a021aaf4-0245-5f6b-b5ce-370b4e7d6d27
-- title:
--   LT: sgs ag NN
-- statement:
--   The LT construction uses the sgs ag NN property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocToolsAgree.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocToolsAgree.lean#L40-L42

import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Definitions.hex_e6.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.LT
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.JA.LT.sgs_agNN (p : B.SS k r) (g : B.Mat k r) :
    B.sgs (agNN p) g = (Matrix.of p.1.2)⁻¹ * g * Matrix.of p.2.2 := by sorry
