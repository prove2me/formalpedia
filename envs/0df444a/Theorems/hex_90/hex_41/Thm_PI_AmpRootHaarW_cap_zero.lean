-- Prove2me | Theorems.hex_90.hex_41.Thm_PI_AmpRootHaarW_cap_zero
-- name    : PI.AmpRootHaarW.cap_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:54:10.857075+00:00
-- url     : https://prove2.me/theorems/9041e8d9-aa19-5b10-81bf-0b68741bfe78
-- title:
--   Amp Root Haar W: cap zero
-- statement:
--   The Amp Root Haar W construction uses the cap zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/MatEqZeroOfSpan.lean#L137-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/MatEqZeroOfSpan.lean#L137-L160

import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}

theorem PI.AmpRootHaarW.cap_zero {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : g ∈ UH (Hpk k r)) {p : Point ℂ (r + 1)}
    (hP : ZhatO k r z z' g = ptMat p) {w : Fin (2 * r + k + 1) → ℂ}
    (hw : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → w i = 0)
    (hw' : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → (g⁻¹ *ᵥ w) i = 0) : w = 0 := by sorry
