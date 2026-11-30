-- Prove2me | Theorems.hex_c4.hex_31.Thm_CrystallineSemistableComparison_HT_CoA_one_tmul
-- name    : CrystallineSemistableComparison.HT.CoA.one_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:17.11002+00:00
-- url     : https://prove2.me/theorems/c431f22c-5c7b-5099-a68b-ef8818e37b30
-- title:
--   Co A: one tmul
-- statement:
--   The Co A construction uses the one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/OneTmul.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/OneTmul.lean#L35-L40

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_70.hex_64.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_OneTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.CoA
open Pb
variable {K B E : Type} [Field K] [CommRing B] [Algebra K B] [CommRing E] (θ : B →+* E)

theorem CrystallineSemistableComparison.HT.CoA.one_tmul {N : Type} [AddCommGroup N] [Module K N] {M H : Type 1} [AddCommGroup M] [Module K M] [AddCommGroup H] [Module K H]
    (lam : N →+ E) (hl : ∀ (k : K) n, lam (k • n) = θ (algebraMap K B k) * lam n) (e : H ≃ₗ[K] M) (n : N) (y : H)
    (φ : Module.Dual K H) : one θ lam hl e (n ⊗ₜ e y) φ = lam n * θ (algebraMap K B (φ y)) := by sorry
