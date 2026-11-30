-- Prove2me | Theorems.hex_5a.hex_a3.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_locmax
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.locmax
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:45.660499+00:00
-- url     : https://prove2.me/theorems/5aa3653f-0150-4640-92ed-89d9e5cc03bd
-- title:
--   Kernel Rank Algebraic: locmax
-- statement:
--   The Kernel Rank Algebraic construction uses the locmax property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L397-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L397-L460

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic
open scoped TensorProduct

theorem PositivityTheory.Xgn.KernelRankAlgebraic.locmax {E : Type} [Field E] [NumberField E] {k W : Type} [Field k] [IsAlgClosed k]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [Module (k ⊗[ℤ] 𝓞 E) W] [IsScalarTower k (k ⊗[ℤ] 𝓞 E) W] (r : ℕ)
    (hch : ∀ a : 𝓞 E,
      (Algebra.lsmul k k W ((1 : k) ⊗ₜ[ℤ] a : k ⊗[ℤ] 𝓞 E) : Module.End k W).charpoly =
      (Algebra.lsmul k k (k ⊗[ℤ] 𝓞 E) ((1 : k) ⊗ₜ[ℤ] a : k ⊗[ℤ] 𝓞 E) :
        Module.End k (k ⊗[ℤ] 𝓞 E)).charpoly ^ r)
    (hker : ∀ a : 𝓞 E, a ≠ 0 → Module.finrank k (LinearMap.ker
      (Algebra.lsmul k k W ((1 : k) ⊗ₜ[ℤ] a : k ⊗[ℤ] 𝓞 E) : Module.End k W)) ≤
        r * padicValNat p (Algebra.norm ℤ a).natAbs)
    (m : Ideal (k ⊗[ℤ] 𝓞 E)) (hm : m.IsMaximal) :
    ∃ x : Fin r → W, (⊤ : Submodule (k ⊗[ℤ] 𝓞 E) W) ≤
      Submodule.span (k ⊗[ℤ] 𝓞 E) (Set.range x) ⊔ m • (⊤ : Submodule (k ⊗[ℤ] 𝓞 E) W) := by sorry
