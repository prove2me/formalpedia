-- Prove2me | Theorems.hex_6f.hex_41.Thm_UpperTheory_Gal_crystallineComparison_mem_Dinv
-- name    : UpperTheory.Gal.crystallineComparison.mem_Dinv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:21:55.118081+00:00
-- url     : https://prove2.me/theorems/6f415389-c9ef-5be1-90c8-e66c2cc0500e
-- title:
--   crystalline Comparison: mem Dinv
-- statement:
--   The crystalline Comparison construction uses the mem Dinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/DinvExact.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/DinvExact.lean#L17-L19

import Mathlib
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
import Definitions.hex_e0.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_DinvExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Module
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison
variable {F G B : Type} [Field F] [Group G] [AddCommGroup B] [Module F B] (σ : G → End F B) (ψ : End F B)
  {L : Type} [Field L] [Algebra F L] {V : Type} [AddCommGroup V] [Module L V] [Module F V] [IsScalarTower F L V]

theorem UpperTheory.Gal.crystallineComparison.mem_Dinv {ρ : Representation L G V} {x : V ⊗[F] B} :
    x ∈ Dinv σ ρ ↔ ∀ g, AlgebraTensorModule.map (ρ g) (σ g) x = x := by sorry
