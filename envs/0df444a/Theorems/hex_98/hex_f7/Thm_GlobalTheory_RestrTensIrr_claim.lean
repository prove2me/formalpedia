-- Prove2me | Theorems.hex_98.hex_f7.Thm_GlobalTheory_RestrTensIrr_claim
-- name    : GlobalTheory.RestrTensIrr.claim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:05:31.33952+00:00
-- url     : https://prove2.me/theorems/98f7f01d-8274-5243-be92-aaae81f5e6cd
-- title:
--   Restr Tens Irr: claim
-- statement:
--   The Restr Tens Irr construction uses the claim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictedTensorProductIrreducibleCountableDimen.lean#L103-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictedTensorProductIrreducibleCountableDimen.lean#L103-L219

import Mathlib
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIrreducibleOfCountableDimensionIrreducibleStatement
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_31.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorProductIrreducibleCountableDimen
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.RestrTensIrr
open GlobalTheory.SmallThetaModules Formalism.MainNotions.KudlaSiegelWeil
variable {ι : Type} [DecidableEq ι] {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)]

theorem GlobalTheory.RestrTensIrr.claim {s ξ₀ : ∀ i, N i} (h0 : Restr s ξ₀) (hne : ∀ i, ξ₀ i ≠ 0)
    (hrank : ∀ i, Module.rank ℂ (N i) ≤ Cardinal.aleph0) (hnt : ∀ i, Nontrivial (N i))
    (Sv : ∀ i, Set (Module.End ℂ (N i)))
    (hirr : ∀ i, ∀ Q : Submodule ℂ (N i), (∀ a ∈ Sv i, ∀ x ∈ Q, a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (Op : ∀ i, Module.End ℂ (N i) → Module.End ℂ (RTens s))
    (hOp : ∀ i, ∀ a ∈ Sv i, ∀ ξ, Restr s ξ →
      Op i a (pureT s ξ) = pureT s (Function.update ξ i (a (ξ i))))
    (S : Finset ι) : ∀ Q : Submodule ℂ (RTens s), (∀ i ∈ S, ∀ a ∈ Sv i, ∀ x ∈ Q, Op i a x ∈ Q) →
      ∀ x ∈ fin s ξ₀ S, x ∈ Q → x ≠ 0 → fin s ξ₀ S ≤ Q := by sorry
