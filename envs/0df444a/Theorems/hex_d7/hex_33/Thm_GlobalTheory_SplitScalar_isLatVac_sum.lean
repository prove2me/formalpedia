-- Prove2me | Theorems.hex_d7.hex_33.Thm_GlobalTheory_SplitScalar_isLatVac_sum
-- name    : GlobalTheory.SplitScalar.isLatVac_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:08:27.860686+00:00
-- url     : https://prove2.me/theorems/d7333eb9-d9ea-563c-bd56-ed4bde936875
-- title:
--   Split Scalar: is Lat Vac sum
-- statement:
--   The Split Scalar construction uses the is Lat Vac sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NotMemSpanOfCommute.lean#L222-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NotMemSpanOfCommute.lean#L222-L283

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotMemSpanOfCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitScalar
open scoped ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem GlobalTheory.SplitScalar.isLatVac_sum {Λ Λ' : AddSubgroup (WO S T)} {e : AE D} (he : IsSplitIdem D e)
    (hd : ∀ u ∈ Λ', ∀ u' ∈ Λ', ψ (symplO S T u u') = 1)
    (hst : ∀ u ∈ Λ', e • u ∈ Λ') (hst' : ∀ u ∈ Λ', cA D e • u ∈ Λ')
    (hoff : ∀ u ∈ Λ', (1 - (e + cA D e)) • u ∈ Λ) {R R' : Finset (WO S T)}
    (hR : ∀ u ∈ R, u ∈ Λ' ∧ IsHalf e u) (hRu : ∀ u ∈ Λ', IsHalf e u → ∃! v, v ∈ R ∧ u - v ∈ Λ)
    (hR' : ∀ u ∈ R', u ∈ Λ' ∧ IsHalf (cA D e) u) (hRu' : ∀ u ∈ Λ', IsHalf (cA D e) u → ∃! v, v ∈ R' ∧ u - v ∈ Λ)
    {f : WO S T → ℂ} (hf : IsLatVac (heisO ψ S T) Λ f) :
    IsLatVac (heisO ψ S T) Λ' (∑ u ∈ R, ∑ u' ∈ R', heisO ψ S T u (heisO ψ S T u' f)) := by sorry
