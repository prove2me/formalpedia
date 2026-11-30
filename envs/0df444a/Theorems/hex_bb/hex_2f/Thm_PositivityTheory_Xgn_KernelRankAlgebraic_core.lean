-- Prove2me | Theorems.hex_bb.hex_2f.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_core
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:36.89868+00:00
-- url     : https://prove2.me/theorems/bb2fe40a-0a5c-4254-b19d-11ec9a321470
-- title:
--   Kernel Rank Algebraic: core
-- statement:
--   The Kernel Rank Algebraic construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L122-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L122-L219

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

theorem PositivityTheory.Xgn.KernelRankAlgebraic.core {k A W ι : Type} [Field k] [CommRing A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W] [FiniteDimensional k W]
    [Fintype ι] (t π : A) (r : ℕ)
    (hch : (Algebra.lsmul k k W t : Module.End k W).charpoly =
      (Algebra.lsmul k k A t : Module.End k A).charpoly ^ r)
    (hnil : IsNilpotent (π * t)) (χ : ι → (A →ₐ[k] k))
    (hinj : Function.Injective fun j => χ j t) (hne : ∀ j, χ j t ≠ 0)
    (hker : Module.finrank k (LinearMap.ker (Algebra.lsmul k k W π : Module.End k W)) ≤
      r * Fintype.card ι) (j : ι) :
    ∃ x : Fin r → W, (⊤ : Submodule A W) ≤
      Submodule.span A (Set.range x) ⊔ (RingHom.ker (χ j)) • (⊤ : Submodule A W) := by sorry
