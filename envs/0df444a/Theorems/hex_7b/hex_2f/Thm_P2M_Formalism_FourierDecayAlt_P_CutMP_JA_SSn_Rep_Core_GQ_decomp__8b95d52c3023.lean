-- Prove2me | Theorems.hex_7b.hex_2f.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_decomp__8b95d52c3023
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_decomp__8b95d52c3023
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:12:27.670352+00:00
-- url     : https://prove2.me/theorems/7b2f478e-2802-5a65-b761-bdf1aa79eb87
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep Core GQ decomp  8b95d52c3023: P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep Core GQ decomp  8b95d52c3023
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep Core GQ decomp  8b95d52c3023 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep Core GQ decomp  8b95d52c3023 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGQQSSFSS.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGQQSSFSS.lean#L54-L60

import Definitions.hex_97.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFCut
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_90.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCRadSpSmooth
import Definitions.hex_62.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFSS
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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_decomp__8b95d52c3023 (a : A) : a = ∑ ρ', ∑ ρ, pj κ ρ' * a * pj κ ρ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«SSn».«Rep».«Core».«GQ».«decomp'» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_decomp__8b95d52c3023
