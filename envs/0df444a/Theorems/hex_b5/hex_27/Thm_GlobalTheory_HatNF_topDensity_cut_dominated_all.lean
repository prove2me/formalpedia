-- Prove2me | Theorems.hex_b5.hex_27.Thm_GlobalTheory_HatNF_topDensity_cut_dominated_all
-- name    : GlobalTheory.HatNF.topDensity_cut_dominated_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:09:23.870482+00:00
-- url     : https://prove2.me/theorems/b527e8b2-9c82-52da-a52f-c3faa0d351f8
-- title:
--   Hat NF: top Density cut dominated all
-- statement:
--   The Hat NF construction uses the top Density cut dominated all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TopDensityCutoffDominatedOfHCXi.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TopDensityCutoffDominatedOfHCXi.lean#L11-L30

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_f9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityDominated
import Definitions.hex_33.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BasicOperatorsPolynomialLiftNoInversePowerStatement
import Definitions.hex_6b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityCutoffDominatedOfHCXi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF

theorem GlobalTheory.HatNF.topDensity_cut_dominated_all :
    GlobalTheory.HCXi.BesselXiIntegrable → Formalism.FourierDecayAlt.P.CutBP.NFTopDomAll := by sorry
