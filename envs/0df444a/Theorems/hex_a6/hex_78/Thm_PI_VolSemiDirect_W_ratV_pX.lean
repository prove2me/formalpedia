-- Prove2me | Theorems.hex_a6.hex_78.Thm_PI_VolSemiDirect_W_ratV_pX
-- name    : PI.VolSemiDirect.W.ratV_pX
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:34:32.984201+00:00
-- url     : https://prove2.me/theorems/a678f7f6-fd73-417e-8109-62f3919c3fec
-- title:
--   W: rat V p X
-- statement:
--   The W construction uses the rat V p X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L49-L56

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

theorem PI.VolSemiDirect.W.ratV_pX (v : Fin M → E) :
    (datR R σ J P T).pX (ratV (F := F) R v) = ratV (F := F) R ((datE σ J P T).pX v) := by sorry
