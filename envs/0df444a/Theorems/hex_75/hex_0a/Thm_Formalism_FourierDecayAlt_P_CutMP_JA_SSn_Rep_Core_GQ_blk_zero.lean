-- Prove2me | Theorems.hex_75.hex_0a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_blk_zero
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ.blk_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:01:50.563271+00:00
-- url     : https://prove2.me/theorems/750a2fad-83b3-5b39-861a-63ce2f77fca0
-- title:
--   GQ: blk zero
-- statement:
--   The GQ construction uses the blk zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGQQSSFSS.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGQQSSFSS.lean#L79-L83

import Definitions.hex_97.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFCut
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_90.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCRadSpSmooth
import Definitions.hex_62.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFSS
import Theorems.hex_03.hex_d3.Thm_Formalism_FourierDecayAlt_P_NFx2_blk_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [Algebra ℂ A]
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A) (S : ℕ → A)

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ.blk_zero (hR : Rai κ S) {l : ℕ} {ρ ρ' : M.Ty P} (h : ¬ M.Up P l ρ ρ') : pj κ ρ' * S l * pj κ ρ = 0 := by sorry
