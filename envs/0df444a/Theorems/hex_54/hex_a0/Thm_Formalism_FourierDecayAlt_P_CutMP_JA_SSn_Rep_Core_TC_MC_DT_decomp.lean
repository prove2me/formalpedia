-- Prove2me | Theorems.hex_54.hex_a0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_DT_decomp
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.DT.decomp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:55:19.50952+00:00
-- url     : https://prove2.me/theorems/54a0b153-8371-5146-b79c-b1db4d483b29
-- title:
--   DT: decomp
-- statement:
--   The DT construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJATCDtrSStab.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJATCDtrSStab.lean#L22-L34

import Definitions.hex_c6.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDatumTransitCut
import Definitions.hex_7c.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSIo
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_29.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSStab
import Theorems.hex_bc.hex_c6.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_decomp
import Theorems.hex_0e.hex_6d.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_decomp
import Theorems.hex_4a.hex_40.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_decomp
import Theorems.hex_b2.hex_4a.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_decomp
import Theorems.hex_ab.hex_56.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_decomp
import Theorems.hex_15.hex_71.Thm_Formalism_FourierDecayAlt_P_NFx2_decomp
import Theorems.hex_1e.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_decomp
import Theorems.hex_71.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x8_decomp
import Theorems.hex_52.hex_12.Thm_PI_StabSplit_Alg_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.DT
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.DT.decomp (z' ν v : Fin (2 * r + k + 1) → ℂ) :
    ∃ (o : Fin (2 * r + k + 1) → ℂ) (α β : ℂ), (∀ i : Fin (2 * r + k + 1), r ≤ i.val → i.val ≤ r + k → o i = 0) ∧
      v = eP k r z' ν v + o + α • z' + β • ν := by sorry
