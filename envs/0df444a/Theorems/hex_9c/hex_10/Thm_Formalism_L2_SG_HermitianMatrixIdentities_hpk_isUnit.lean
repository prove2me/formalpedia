-- Prove2me | Theorems.hex_9c.hex_10.Thm_Formalism_L2_SG_HermitianMatrixIdentities_hpk_isUnit
-- name    : Formalism.L2.SG.HermitianMatrixIdentities.hpk_isUnit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:33:08.846979+00:00
-- url     : https://prove2.me/theorems/9c104368-68aa-55db-98bf-c81218ba4741
-- title:
--   Hermitian Matrix Identities: hpk is Unit
-- statement:
--   The Hermitian Matrix Identities construction uses the hpk is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/HermitianMatrixIdentities.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/HermitianMatrixIdentities.lean#L12-L13

import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_8c.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HermitianMatrixIdentities
import Theorems.hex_db.hex_3e.Thm_Formalism_FourierDecayAlt_P_B4_hpk_isUnit
import Theorems.hex_64.hex_a7.Thm_PI_QnHermHaar_HermitianAdjointLemmas_hpk_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.QuantumDeterminants
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.HermitianMatrixIdentities
variable {k r : ℕ}

theorem Formalism.L2.SG.HermitianMatrixIdentities.hpk_isUnit : IsUnit (Hpk k r).det := by sorry
