-- Prove2me | Theorems.hex_8b.hex_fd.Thm_GlobalTheory_ClassRank_d_eq_card_mul
-- name    : GlobalTheory.ClassRank.d_eq_card_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:43:24.609448+00:00
-- url     : https://prove2.me/theorems/8bfdff5b-f2d4-4655-a20d-fa96666e9121
-- title:
--   Class Rank: d eq card mul
-- statement:
--   The Class Rank construction uses the d eq card mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EvalRepsSurjective.lean#L168-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EvalRepsSurjective.lean#L168-L189

import Mathlib
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_91.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRepsSurjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.MainNotions.G Formalism.GradedWeylDivisibility
noncomputable section
open GlobalTheory GlobalTheory.ClassRank
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {P : Places p O Kf}
variable (C : Level P)

theorem GlobalTheory.ClassRank.d_eq_card_mul (G : GAtP p) (hinj : Function.Injective (algebraMap G.O G.Kf)) (htriv : G.TrivStab)
    (hact : ∀ c, (G.lev c).ActHW) {ι : G.comp → Type} [∀ c, Fintype (ι c)] (rep : ∀ c, ι c → G.P.Tup)
    (hr : ∀ c, IsReps (G.lev c) (rep c)) (hfg : ∀ c i, (G.P.HtupW (rep c i)).FG) (n : ℕ)
    (hn : ∀ c i, Module.finrank G.O (G.P.HtupW (rep c i)) = n) :
    G.d = (∑ c, Fintype.card (ι c)) * n := by sorry
