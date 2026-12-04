-- Prove2me | Theorems.hex_4c.hex_4d.Thm_GlobalTheory_RealQuot_SemisimpleSpan_exists_stab_compl_of_iSup
-- name    : GlobalTheory.RealQuot.SemisimpleSpan.exists_stab_compl_of_iSup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:21:08.261767+00:00
-- url     : https://prove2.me/theorems/4c4df9b3-b442-5bde-94ea-35085a6e6fbd
-- title:
--   Semisimple Span: exists stab compl of i Sup
-- statement:
--   The Semisimple Span construction uses the exists stab compl of i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsStableComplementOfIrreducibleSpanIntertwin.lean#L26-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsStableComplementOfIrreducibleSpanIntertwin.lean#L26-L90

import Mathlib
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_04.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsStableComplementOfIrreducibleSpanIntertwin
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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
noncomputable section
open GlobalTheory GlobalTheory.RealQuot GlobalTheory.RealQuot.SemisimpleSpan
open GlobalTheory.RealQuot

theorem GlobalTheory.RealQuot.SemisimpleSpan.exists_stab_compl_of_iSup {ι κ M : Type} [AddCommGroup M] [Module ℂ M] (σ : ι → Module.End ℂ M)
    (W : κ → Submodule ℂ M) (hW : ∀ k, IsStab σ (W k))
    (hs : ∀ k (V : Submodule ℂ M), IsStab σ V → V ≤ W k → V = ⊥ ∨ V = W k) (htop : ⨆ k, W k = ⊤) :
    ∀ N : Submodule ℂ M, IsStab σ N → ∃ N' : Submodule ℂ M, IsStab σ N' ∧ IsCompl N N' := by sorry
