-- Prove2me | Theorems.hex_b9.hex_86.Thm_GlobalTheory_SymTieExists_exists_tame
-- name    : GlobalTheory.SymTieExists.exists_tame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:14:25.462156+00:00
-- url     : https://prove2.me/theorems/b9868c24-5bf8-5320-8196-70791ecb57d4
-- title:
--   Sym Tie Exists: exists tame
-- statement:
--   The Sym Tie Exists construction uses the exists tame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAddChar.lean#L76-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAddChar.lean#L76-L96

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

theorem GlobalTheory.SymTieExists.exists_tame (r : 𝒪[k] →+* F) (h0 : ∀ x : 𝒪[k], valuation k (x : k) < 1 → r x = 0) (χ : Fˣ →* ℂˣ) :
    ∃ μ : kˣ →* ℂˣ, IsTame μ ∧ ∀ u : (𝒪[k])ˣ, μ (Units.map (𝒪[k]).subtype.toMonoidHom u) = χ (Units.map r.toMonoidHom u) := by sorry
