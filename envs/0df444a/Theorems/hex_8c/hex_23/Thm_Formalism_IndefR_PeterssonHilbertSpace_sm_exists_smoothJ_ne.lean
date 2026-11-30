-- Prove2me | Theorems.hex_8c.hex_23.Thm_Formalism_IndefR_PeterssonHilbertSpace_sm_exists_smoothJ_ne
-- name    : Formalism.IndefR.PeterssonHilbertSpace.sm_exists_smoothJ_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:04.812133+00:00
-- url     : https://prove2.me/theorems/8c238613-ba41-58e5-a86b-1d910e9df20d
-- title:
--   Petersson Hilbert Space: sm exists smooth J ne
-- statement:
--   The Petersson Hilbert Space construction uses the sm exists smooth J ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SmExpSmulContDiff.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SmExpSmulContDiff.lean#L87-L98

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

theorem Formalism.IndefR.PeterssonHilbertSpace.sm_exists_smoothJ_ne (ε : Fin n → Bool) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (hσ : PI.UpqRep.IsURepOn (PI.UpqRep.UJset ε) σ) :
    ∃ w : H, w ≠ 0 ∧ PI.KFinSmoothW.SmoothJ ε σ w := by sorry
