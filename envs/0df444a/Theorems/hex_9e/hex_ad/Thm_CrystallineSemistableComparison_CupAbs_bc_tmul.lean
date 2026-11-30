-- Prove2me | Theorems.hex_9e.hex_ad.Thm_CrystallineSemistableComparison_CupAbs_bc_tmul
-- name    : CrystallineSemistableComparison.CupAbs.bc_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:50.201792+00:00
-- url     : https://prove2.me/theorems/9ead5643-003d-5871-9dcf-420bf2676fef
-- title:
--   Cup Abs: bc tmul
-- statement:
--   The Cup Abs construction uses the bc tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/CupAbs.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/CupAbs.lean#L26-L28

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_68.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_CupAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.CupAbs
universe w₁ w₂ w₃ u₁ u₂ u₃
variable {R : Type} [CommRing R] (A : Type) [CommRing A] [Algebra R A]
  {M : Type u₁} {N : Type u₂} {P : Type u₃} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

theorem CrystallineSemistableComparison.CupAbs.bc_tmul (f : M →ₗ[R] N →ₗ[R] P) (m : M) (n : N) :
    bc A f ((1 : A) ⊗ₜ[R] m) ((1 : A) ⊗ₜ[R] n) = (1 : A) ⊗ₜ[R] f m n := by sorry
