-- Prove2me | Theorems.hex_93.hex_98.Thm_P2M_PI_VolSemiDirect_W_ratV_sub__400d00d89528
-- name    : P2M_PI_VolSemiDirect_W_ratV_sub__400d00d89528
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:57:32.567938+00:00
-- url     : https://prove2.me/theorems/9398a61c-7c7e-4b84-ac36-34e73becd281
-- title:
--   P2 M PI Vol Semi Direct W rat V sub  400d00d89528: P2 M PI Vol Semi Direct W rat V sub  400d00d89528
-- statement:
--   The P2 M PI Vol Semi Direct W rat V sub  400d00d89528 construction uses the P2 M PI Vol Semi Direct W rat V sub  400d00d89528 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L41-L43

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

theorem P2M_PI_VolSemiDirect_W_ratV_sub__400d00d89528 (x y : Fin M → E) :
    ratV (F := F) R (x - y) = ratV (F := F) R x - ratV (F := F) R y := by sorry

alias «PI».«VolSemiDirect».«W».«ratV_sub'» := P2M_PI_VolSemiDirect_W_ratV_sub__400d00d89528
