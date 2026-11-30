-- Prove2me | Theorems.hex_98.hex_a2.Thm_PI_NRCW_core_Z
-- name    : PI.NRCW.core_Z
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:44:33.404871+00:00
-- url     : https://prove2.me/theorems/98a20a26-305b-5114-a8c3-1b7a9cb1f167
-- title:
--   NRCW: core Z
-- statement:
--   The NRCW construction uses the core Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L157-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L157-L172

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_7f.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_IsLoUniConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open Formalism.MainNotions.S PI.PairValDefs Matrix
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K]

theorem PI.NRCW.core_Z {r : ℕ} (Z₁ Z₂ N M : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (hN : IsUpUni N) (hM : IsUpUni M)
    (h : Nᴴ * Z₂ = Z₁ * M) :
    ∃ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) K, IsLoUni A ∧ IsUpUni B ∧
      ZhatOM Z₂ = A * ZhatOM Z₁ * B ∧ sgLo A + sgUp B = -(star (sgUp N) + sgUp M) := by sorry
