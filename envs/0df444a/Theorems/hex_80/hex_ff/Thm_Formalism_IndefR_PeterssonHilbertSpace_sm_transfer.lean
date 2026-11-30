-- Prove2me | Theorems.hex_80.hex_ff.Thm_Formalism_IndefR_PeterssonHilbertSpace_sm_transfer
-- name    : Formalism.IndefR.PeterssonHilbertSpace.sm_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:09:11.108057+00:00
-- url     : https://prove2.me/theorems/80ffeca0-2cc3-4449-9214-1d704f3df2af
-- title:
--   Petersson Hilbert Space: sm transfer
-- statement:
--   The Petersson Hilbert Space construction uses the sm transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SmExpSmulContDiff.lean#L53-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SmExpSmulContDiff.lean#L53-L85

import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Definitions.hex_c8.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_Garding
import Definitions.hex_bc.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_DenseWeakVectors
import Definitions.hex_43.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselDerivatives_ExpSup
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter
open scoped ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.PeterssonHilbertSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem Formalism.IndefR.PeterssonHilbertSpace.sm_transfer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε : Fin n → Bool)
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (P G : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P)
    (hG : Pᴴ * Formalism.REAL.Jm ε * P = G) (Lie : Set (Matrix (Fin n) (Fin n) ℂ))
    (hLie : ∀ X ∈ Lie, Xᴴ * G + G * X = 0) (w : H)
    (hs : PI.UpqRep.SmoothOnH (PI.UpqRep.Jm ε) (fun g => σ g w)) :
    Formalism.L2.Theta.SmoothVec Lie (fun g => σ (P * g * P⁻¹)) w := by sorry
