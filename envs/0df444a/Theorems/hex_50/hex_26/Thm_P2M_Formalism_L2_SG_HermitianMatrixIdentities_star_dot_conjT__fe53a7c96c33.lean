-- Prove2me | Theorems.hex_50.hex_26.Thm_P2M_Formalism_L2_SG_HermitianMatrixIdentities_star_dot_conjT__fe53a7c96c33
-- name    : P2M_Formalism_L2_SG_HermitianMatrixIdentities_star_dot_conjT__fe53a7c96c33
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:35:02.875146+00:00
-- url     : https://prove2.me/theorems/5026e822-0252-5880-96b4-7dcc836d27c9
-- title:
--   P2 M Formalism L2 SG Hermitian Matrix Identities star dot conj T  fe53a7c96c33: P2 M Formalism L2 SG Hermitian Matrix Identities star dot conj T  fe53a7c96c33
-- statement:
--   The P2 M Formalism L2 SG Hermitian Matrix Identities star dot conj T  fe53a7c96c33 construction uses the P2 M Formalism L2 SG Hermitian Matrix Identities star dot conj T  fe53a7c96c33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/HermitianMatrixIdentities.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/HermitianMatrixIdentities.lean#L15-L17

import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_8c.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HermitianMatrixIdentities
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

theorem P2M_Formalism_L2_SG_HermitianMatrixIdentities_star_dot_conjT__fe53a7c96c33 {n m : Type*} [Fintype n] [Fintype m] (Q : Matrix n m ℂ) (x : m → ℂ) (y : n → ℂ) :
    star x ⬝ᵥ (Qᴴ *ᵥ y) = star (Q *ᵥ x) ⬝ᵥ y := by sorry

alias «Formalism».«L2».«SG».«HermitianMatrixIdentities».«star_dot_conjT'» := P2M_Formalism_L2_SG_HermitianMatrixIdentities_star_dot_conjT__fe53a7c96c33
