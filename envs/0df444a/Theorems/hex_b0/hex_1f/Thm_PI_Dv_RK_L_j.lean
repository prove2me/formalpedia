-- Prove2me | Theorems.hex_b0.hex_1f.Thm_PI_Dv_RK_L_j
-- name    : PI.Dv.RK.L_j
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:53:20.273814+00:00
-- url     : https://prove2.me/theorems/b01fe88a-d301-442b-935e-0d1dabf890d2
-- title:
--   RK: L j
-- statement:
--   The RK construction uses the L j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RationalKernels/OfMulEps.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RationalKernels/OfMulEps.lean#L43-L46

import Mathlib
import Definitions.hex_77.hex_1a.Def_Formalism_PeriodIntegrals_SameFormAllLevels
import Definitions.hex_c9.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RationalKernels_OfMulEps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.RK
open MonoidAlgebra
variable {K : Type} [Field K] {σ : K →+* ℂ} {G : Type} [Group G] [Fintype G] {T : GoodSet K G}
  {EE : Type} [AddCommGroup EE] [Module ℂ EE] {ρE : Representation ℂ G EE}
variable (M : GMap K σ G T EE ρE)

theorem PI.Dv.RK.L_j (z : MonoidAlgebra K G) (x : M.VK) :
    L M z (M.j x) = M.j (M.rhoK.asAlgebraHom z x) := by sorry
