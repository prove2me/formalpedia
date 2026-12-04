-- Prove2me | Theorems.hex_6b.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_inverse_boost_first_unit_norm
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC.inverse_boost_first_unit_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:10:39.444203+00:00
-- url     : https://prove2.me/theorems/6b9cabf2-ad33-50d9-b892-2bb7443c535c
-- title:
--   DC: inverse boost first unit norm
-- statement:
--   The DC construction uses the inverse boost first unit norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRDatumConst.lean#L145-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRDatumConst.lean#L145-L149

import Definitions.hex_0f.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPolyRadialCut
import Definitions.hex_24.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheSectionStab
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec Formalism.FourierDecayAlt.P.TheSecStab
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC.inverse_boost_first_unit_norm (hk : 1 ≤ k) {b : Fin (k + 1) → ℂ} {T' : ℝ} (hT' : 0 < T') (hb : herm (Hb k) b b = -(T' : ℂ)) :
    herm (Hb k) ((gB k b T')⁻¹ *ᵥ Pi.single 0 1) ((gB k b T')⁻¹ *ᵥ Pi.single 0 1) = 1 := by sorry
