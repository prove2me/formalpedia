-- Prove2me | Theorems.hex_d1.hex_45.Thm_P2M_Formalism_L2_SG_Pf_CapCoef_exp_conj__35ffb512910d
-- name    : P2M_Formalism_L2_SG_Pf_CapCoef_exp_conj__35ffb512910d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:48:30.600974+00:00
-- url     : https://prove2.me/theorems/d145eeee-bf7b-5e1d-8e9c-84b621fb0266
-- title:
--   P2 M Formalism L2 SG Pf Cap Coef exp conj  35ffb512910d: P2 M Formalism L2 SG Pf Cap Coef exp conj  35ffb512910d
-- statement:
--   The P2 M Formalism L2 SG Pf Cap Coef exp conj  35ffb512910d construction uses the P2 M Formalism L2 SG Pf Cap Coef exp conj  35ffb512910d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CapCoefGen.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CapCoefGen.lean#L67-L73

import Mathlib
import Definitions.hex_02.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharG
import Definitions.hex_e9.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QuasiDeterminantConjInv
import Definitions.hex_6a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_AdjointEquivalence
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_30.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CapCoefGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CapCoef
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {P Q : Matrix (Fin n) (Fin n) ℂ}

theorem P2M_Formalism_L2_SG_Pf_CapCoef_exp_conj__35ffb512910d (hQP : Q * P = 1) (hPQ : P * Q = 1) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    P * NormedSpace.exp ((t : ℂ) • X) * Q = NormedSpace.exp ((t : ℂ) • (P * X * Q)) := by sorry

alias «Formalism».«L2».«SG».«Pf».«CapCoef».«exp_conj'» := P2M_Formalism_L2_SG_Pf_CapCoef_exp_conj__35ffb512910d
