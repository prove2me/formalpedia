-- Prove2me | Theorems.hex_b7.hex_a4.Thm_GlobalTheory_SepReal_powerIntegrability_continuous_hsn_umat
-- name    : GlobalTheory.SepReal.powerIntegrability.continuous_hsn_umat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:04:40.047502+00:00
-- url     : https://prove2.me/theorems/b7a4ae64-794d-5659-bbbd-f3787f21a51d
-- title:
--   power Integrability: continuous hsn umat
-- statement:
--   The power Integrability construction uses the continuous hsn umat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NegativeNormPowerIntegrableOfBallVolume.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NegativeNormPowerIntegrableOfBallVolume.lean#L28-L33

import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_25.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeNormPowerIntegrableOfBallVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.powerIntegrability

theorem GlobalTheory.SepReal.powerIntegrability.continuous_hsn_umat {m : ℕ} (ε : Fin m → Bool) : Continuous fun g : UJ ε => hsn (umat g) := by sorry
