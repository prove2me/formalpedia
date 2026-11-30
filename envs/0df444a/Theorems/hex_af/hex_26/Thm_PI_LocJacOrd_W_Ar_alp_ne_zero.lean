-- Prove2me | Theorems.hex_af.hex_26.Thm_PI_LocJacOrd_W_Ar_alp_ne_zero
-- name    : PI.LocJacOrd.W.Ar.alp_ne_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:20:47.166803+00:00
-- url     : https://prove2.me/theorems/af26e072-1003-4d48-b208-a360c1878f01
-- title:
--   Ar: alp ne zero
-- statement:
--   The Ar construction uses the alp ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalJacobianOrder/AbsVNeZero.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalJacobianOrder/AbsVNeZero.lean#L64-L68

import Mathlib
import Definitions.hex_8a.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianOrder_Development
import Definitions.hex_33.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianOrder_AbsVNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocJacOrd PI.LocJacOrd.W PI.LocJacOrd.W.Ar
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain PI.LocJacOrd
open scoped TensorProduct Classical
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem PI.LocJacOrd.W.Ar.alp_ne_zero (r : ℕ) (i : Fin (r + 1)) : alp v r i ≠ 0 := by sorry
