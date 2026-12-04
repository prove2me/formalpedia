-- Prove2me | Theorems.hex_50.hex_86.Thm_GlobalTheory_RestrTensIrr_fin_stable
-- name    : GlobalTheory.RestrTensIrr.fin_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:02:56.490791+00:00
-- url     : https://prove2.me/theorems/50867296-f3cf-58a9-9b16-25cb4db15856
-- title:
--   Restr Tens Irr: fin stable
-- statement:
--   The Restr Tens Irr construction uses the fin stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictedTensorProductIrreducibleCountableDimen.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictedTensorProductIrreducibleCountableDimen.lean#L40-L52

import Mathlib
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIrreducibleOfCountableDimensionIrreducibleStatement
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_31.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorProductIrreducibleCountableDimen
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin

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

theorem GlobalTheory.RestrTensIrr.fin_stable {s ξ₀ : ∀ i, N i} (h0 : Restr s ξ₀) (S : Finset ι) {i : ι} (hi : i ∈ S)
    (T : Module.End ℂ (RTens s)) (a : Module.End ℂ (N i))
    (hT : ∀ ξ, Restr s ξ → T (pureT s ξ) = pureT s (Function.update ξ i (a (ξ i)))) :
    ∀ x ∈ fin s ξ₀ S, T x ∈ fin s ξ₀ S := by sorry
