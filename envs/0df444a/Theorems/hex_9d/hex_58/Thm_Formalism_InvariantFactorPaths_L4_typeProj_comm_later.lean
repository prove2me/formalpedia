-- Prove2me | Theorems.hex_9d.hex_58.Thm_Formalism_InvariantFactorPaths_L4_typeProj_comm_later
-- name    : Formalism.InvariantFactorPaths.L4.typeProj_comm_later
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:35:09.59752+00:00
-- url     : https://prove2.me/theorems/9d5883a5-7f46-48e2-b9d1-85d6967b54bb
-- title:
--   L4: type Proj comm later
-- statement:
--   The L4 construction uses the type Proj comm later property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/FirstWeightLeOfSupport.lean#L478-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/FirstWeightLeOfSupport.lean#L478-L484

import Definitions.hex_40.hex_eb.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_InitPartZeroXMul
import Definitions.hex_39.hex_f1.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_FirstWeightLeOfSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.CountingSumsFrames MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {N r : ℕ}

theorem Formalism.InvariantFactorPaths.L4.typeProj_comm_later (LL : Letters N) (j j' : ℕ) (hjj : j ≤ j') (T : Set (Fin r → ℤ))
    (P : MvPolynomial (Fin N × Fin r) ℚ_[p] →ₗ[ℚ_[p]] MvPolynomial (Fin N × Fin r) ℚ_[p])
    (hP : IsTypeProj p LL j univ T P) (c d : Fin r) (x : MvPolynomial (Fin N × Fin r) ℚ_[p]) :
    P (glAct p LL j' c d x) = glAct p LL j' c d (P x) := by sorry
