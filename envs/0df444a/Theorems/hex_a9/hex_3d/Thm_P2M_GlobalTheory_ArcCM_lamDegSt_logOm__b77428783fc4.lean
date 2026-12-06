-- Prove2me | Theorems.hex_a9.hex_3d.Thm_P2M_GlobalTheory_ArcCM_lamDegSt_logOm__b77428783fc4
-- name    : P2M_GlobalTheory_ArcCM_lamDegSt_logOm__b77428783fc4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:07.288557+00:00
-- url     : https://prove2.me/theorems/a93d9aa8-6879-50ed-8e59-c5822bdd4f8a
-- title:
--   P2 M Global Theory Arc CM lam Deg St log Om  b77428783fc4: P2 M Global Theory Arc CM lam Deg St log Om  b77428783fc4
-- statement:
--   The P2 M Global Theory Arc CM lam Deg St log Om  b77428783fc4 construction uses the P2 M Global Theory Arc CM lam Deg St log Om  b77428783fc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LamDegreeParameters.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LamDegreeParameters.lean#L10-L11

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_16.hex_69.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmLieStatementsIffLibrary
import Definitions.hex_cd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamIndLenDeg
import Definitions.hex_89.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LamDegreeParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM

theorem P2M_GlobalTheory_ArcCM_lamDegSt_logOm__b77428783fc4 : Known → ∀ (D : D7) (T : Core D) (large₂ : SizeData₂ D), T.Q.Pins → GlobalTheory.LamF.LamDegSt T.Q.H large₂.logOm := by sorry

alias «GlobalTheory».«ArcCM».«lamDegSt_logOm₂» := P2M_GlobalTheory_ArcCM_lamDegSt_logOm__b77428783fc4
