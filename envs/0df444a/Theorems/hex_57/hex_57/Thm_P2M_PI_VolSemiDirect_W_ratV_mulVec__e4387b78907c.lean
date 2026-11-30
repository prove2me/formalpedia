-- Prove2me | Theorems.hex_57.hex_57.Thm_P2M_PI_VolSemiDirect_W_ratV_mulVec__e4387b78907c
-- name    : P2M_PI_VolSemiDirect_W_ratV_mulVec__e4387b78907c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:56:30.801292+00:00
-- url     : https://prove2.me/theorems/5757dad2-4e7a-40fe-9fac-2d990eff627a
-- title:
--   P2 M PI Vol Semi Direct W rat V mul Vec  e4387b78907c: P2 M PI Vol Semi Direct W rat V mul Vec  e4387b78907c
-- statement:
--   The P2 M PI Vol Semi Direct W rat V mul Vec  e4387b78907c construction uses the P2 M PI Vol Semi Direct W rat V mul Vec  e4387b78907c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L85-L88

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E) {r : ℕ} (P : Frame E M r) (T : F)
variable {σ J P T}
variable (R : Type) [CommRing R] [Algebra F R]

theorem P2M_PI_VolSemiDirect_W_ratV_mulVec__e4387b78907c (Q : Matrix (Fin M) (Fin M) E) (x : Fin M → E) :
    ratV (F := F) R (Q *ᵥ x) = (Q.map (inclR (F := F) R)) *ᵥ ratV (F := F) R x := by sorry

alias «PI».«VolSemiDirect».«W».«ratV_mulVec'» := P2M_PI_VolSemiDirect_W_ratV_mulVec__e4387b78907c
