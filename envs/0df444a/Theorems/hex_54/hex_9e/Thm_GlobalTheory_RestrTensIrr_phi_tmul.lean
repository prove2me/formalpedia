-- Prove2me | Theorems.hex_54.hex_9e.Thm_GlobalTheory_RestrTensIrr_phi_tmul
-- name    : GlobalTheory.RestrTensIrr.phi_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:03:05.227208+00:00
-- url     : https://prove2.me/theorems/549eed4a-f78b-5963-8936-f89cda7f5a59
-- title:
--   Restr Tens Irr: phi tmul
-- statement:
--   The Restr Tens Irr construction uses the phi tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictedTensorProductIrreducibleCountableDimen.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictedTensorProductIrreducibleCountableDimen.lean#L100-L101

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

theorem GlobalTheory.RestrTensIrr.phi_tmul (s ξ₀ : ∀ i, N i) (S : Finset ι) (j : ι) (f : N j →ₗ[ℂ] ℂ) (n : N j) (y : fin s ξ₀ S) :
    phi s ξ₀ S j f (n ⊗ₜ y) = ins s j f n y := by sorry
