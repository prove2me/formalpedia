-- Prove2me | Theorems.hex_b5.hex_09.Thm_GlobalTheory_T_topDensity_cutoff_dominated_of_HC_xi
-- name    : GlobalTheory.T.topDensity_cutoff_dominated_of_HC_xi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:14:43.17285+00:00
-- url     : https://prove2.me/theorems/b509dd4d-0d90-5d3d-96ec-65b2d837acc8
-- title:
--   T: top Density cutoff dominated of HC xi
-- statement:
--   The T construction uses the top Density cutoff dominated of HC xi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TopDensityCutoffDominatedOfHCXiStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TopDensityCutoffDominatedOfHCXiStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityCutoffDominatedOfHCXi
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_07.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityCutoffDominatedOfHCXiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.topDensity_cutoff_dominated_of_HC_xi : GlobalTheory.HCXi.BesselXiIntegrable → Formalism.FourierDecayAlt.P.CutBP.NFTopDomAll := by sorry
