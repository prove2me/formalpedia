-- Prove2me | Theorems.hex_5b.hex_4f.Thm_PI_VolSemiDirect_W_piG_rat
-- name    : PI.VolSemiDirect.W.piG_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:01:50.867643+00:00
-- url     : https://prove2.me/theorems/5b4f18ab-543f-579c-b494-edd4aa04a847
-- title:
--   W: pi G rat
-- statement:
--   The W construction uses the pi G rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L119-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L119-L189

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
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} {P : Frame E M r} {T : F}

theorem PI.VolSemiDirect.W.piG_rat (hinj : Function.Injective (inclR (F := F) R : E →+* R ⊗[F] E))
    (hσσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) (hP : P.IsStd σ J T)
    (g : HA R σ J) (hg : g ∈ S0 R σ J P) (hr : g ∈ HFinIn R σ J) :
    piG hσσ hJ hP g hg ∈ HFinIn R σ J := by sorry
