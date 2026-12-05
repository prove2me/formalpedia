-- Prove2me | Theorems.hex_a1.hex_9c.Thm_GlobalTheory_SymTieExists_exists_addChar
-- name    : GlobalTheory.SymTieExists.exists_addChar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:26:02.33735+00:00
-- url     : https://prove2.me/theorems/a19cefa4-6d8d-5e1f-957c-5e4a2f04323d
-- title:
--   Sym Tie Exists: exists add Char
-- statement:
--   The Sym Tie Exists construction uses the exists add Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAddChar.lean#L39-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAddChar.lean#L39-L74

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsSymmetricPositionLevel
import Definitions.hex_8e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAddChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymTieExists
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
variable {k : Type} [Field k] [ValuativeRel k] {F : Type} [CommRing F]

theorem GlobalTheory.SymTieExists.exists_addChar (ϖ : kˣ) (hϖ : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) (r : 𝒪[k] →+* F) (hr : Function.Surjective r)
    (h0 : ∀ x : 𝒪[k], valuation k (x : k) < 1 → r x = 0) (α : AddChar F Circle) (hα : α ≠ 1) :
    ∃ ψ : AddChar k Circle, HasConductor ψ 1 ∧ ∀ x : 𝒪[k], ψ ((x : k) / ϖ) = α (r x) := by sorry
