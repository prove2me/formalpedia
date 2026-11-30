-- Prove2me | Theorems.hex_4c.hex_11.Thm_GlobalTheory_OrbFinAf_coeff_isIntV_eventually
-- name    : GlobalTheory.OrbFinAf.coeff_isIntV_eventually
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:08:15.141526+00:00
-- url     : https://prove2.me/theorems/4c116fbd-dde5-553c-97e3-36811ff7c114
-- title:
--   Orb Fin Af: coeff is Int V eventually
-- statement:
--   The Orb Fin Af construction uses the coeff is Int V eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyCompletedTensorMatrixSplitSemilocal.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyCompletedTensorMatrixSplitSemilocal.lean#L19-L28

import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_89.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralMatrixUnitsAtPlacesStatement
import Definitions.hex_e6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixUnitsGiveMatrixAlgebraIso
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfMonicAevalPowersLinearIndependentStatement
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralLocalCenterFiniteMaximalIdealsStatement
import Definitions.hex_bd.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowersLinearIndependentOverLocalTensorCenterStatement
import Definitions.hex_8c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTensorCenterInclusionInjectiveCentralFinranStatement
import Definitions.hex_33.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompletedTensorMatrixSplitSemilocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf

theorem GlobalTheory.OrbFinAf.coeff_isIntV_eventually (p : ℕ) [Fact p.Prime] (G : HTGroup p) (f : Polynomial G.F) :
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)),
      ∀ i, IsIntV G v ((1 : Qv v) ⊗ₜ[ℚ] algebraMap G.F G.C (f.coeff i)) := by sorry
