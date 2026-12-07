-- Prove2me | Theorems.hex_96.hex_f0.Thm_GlobalTheory_EigenThreePlaces_exists_isCut0
-- name    : GlobalTheory.EigenThreePlaces.exists_isCut0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:03:07.356132+00:00
-- url     : https://prove2.me/theorems/96f0785d-b559-5bf6-82b0-8331732e2b97
-- title:
--   Eigen Three Places: exists is Cut0
-- statement:
--   The Eigen Three Places construction uses the exists is Cut0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliEigenfunctionBoundThreePlaces.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliEigenfunctionBoundThreePlaces.lean#L16-L20

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_d7.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBPEqNF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_90.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JetBoundEqualTypesThreePlacesOfXiIntegrableStatement
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TendstoLevelZeroFormCutoffPowMulOfDominationStatement
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroEnergyBoundDecayingCasimirEigenfunctionStatement
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSumOfCompactCoefficientPositivityStatement
import Definitions.hex_5a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionBoundThreePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.EigenThreePlaces

theorem GlobalTheory.EigenThreePlaces.exists_isCut0 : ∃ χ : ℝ → ℝ, C6.IsCut0 χ := by sorry
