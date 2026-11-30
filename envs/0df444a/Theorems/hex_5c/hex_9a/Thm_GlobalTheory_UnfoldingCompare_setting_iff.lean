-- Prove2me | Theorems.hex_5c.hex_9a.Thm_GlobalTheory_UnfoldingCompare_setting_iff
-- name    : GlobalTheory.UnfoldingCompare.setting_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:12:17.293541+00:00
-- url     : https://prove2.me/theorems/5c9ac4c8-028e-5170-bbc8-dfa3e037e35f
-- title:
--   Unfolding Compare: setting iff
-- statement:
--   The Unfolding Compare construction uses the setting iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L280-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L280-L310

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnfoldingCompare
open NumberField MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped ENNReal TensorProduct

theorem GlobalTheory.UnfoldingCompare.setting_iff (D : D7) : letI := D.host.cmStar
    ∀ R : ∀ (W W' : HSpace D.host.E), (W'.V →ₗ[D.host.E] W.V) → Prop,
    (∀ (W : HSpace D.host.E) (P Q : ℕ), W.SigOK → (∀ τ, W.sig τ = (P, Q)) → 3 ≤ W.rank →
      ∀ s : Bool, (if s then 1 ≤ P else 1 ≤ Q) →
      ∀ x : W.V, W.hT x x = (if s then 1 else -1) → x ∈ W.L0 →
      ∀ (W' : HSpace D.host.E) (ι : W'.V →ₗ[D.host.E] W.V),
        HSpace.IsIsomEmb W' W ι → LinearMap.range ι = LinearMap.ker (W.hT x) → W'.SigOK →
        (∀ τ, W'.sig τ = (if s then (P - 1, Q) else (P, Q - 1))) → R W W' ι →
        IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.UnfoldAt D W W' P Q (if s then P - 1 else P) (if s then Q else Q - 1)
          (if s then 1 else -1) x) ↔
    ∀ (W W' : HSpace D.host.E) (P Q P' Q' : ℕ) (s : Bool) (x : W.V) (ι : W'.V →ₗ[D.host.E] W.V),
      IndefiniteRowSideFullHecke.LatticeTensorUnfolding.HidaSetting W W' P Q P' Q' s x ι → R W W' ι → IndefiniteRowSideFullHecke.LatticeTensorUnfolding.UnfoldAt D W W' P Q P' Q' s x := by sorry
