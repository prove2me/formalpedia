-- Prove2me | Theorems.hex_a1.hex_a5.Thm_GlobalTheory_UpperUnipotentProductInertiaEigenvalues_isUpUni_mul
-- name    : GlobalTheory.UpperUnipotentProductInertiaEigenvalues.isUpUni_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:51:25.629758+00:00
-- url     : https://prove2.me/theorems/a1a52f87-55af-4619-8f15-4199081260d4
-- title:
--   Upper Unipotent Product Inertia Eigenvalues: is Up Uni mul
-- statement:
--   The Upper Unipotent Product Inertia Eigenvalues construction uses the is Up Uni mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUpUniMulAlt.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUpUniMulAlt.lean#L9-L26

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMulAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1
open GlobalTheory GlobalTheory.UpperUnipotentProductInertiaEigenvalues

theorem GlobalTheory.UpperUnipotentProductInertiaEigenvalues.isUpUni_mul {K : Type u_1} [inst : CommRing K] {N : ℕ} {U B : Matrix (Fin N) (Fin N) K}
    (hU : Formalism.MainNotions.S.IsUpUni U) (hB : Formalism.MainNotions.S.IsUpUni B) : Formalism.MainNotions.S.IsUpUni (U * B) := by sorry
