-- Prove2me | Theorems.hex_98.hex_30.Thm_GlobalTheory_CuspFactor_span_stable
-- name    : GlobalTheory.CuspFactor.span_stable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:38:07.721132+00:00
-- url     : https://prove2.me/theorems/98302c5a-8177-5cec-a7e6-691dfdc81233
-- title:
--   Cusp Factor: span stable
-- statement:
--   The Cusp Factor construction uses the span stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L39-L47

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {G V W W' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CuspFactor.span_stable (τ : Representation ℂ G V) (ρ : Representation ℂ G W) (T : IntertwiningMap τ τ) {v : V}
    (hv : v ∈ ⨆ f : IntertwiningMap ρ τ, LinearMap.range f.toLinearMap) :
    T v ∈ ⨆ f : IntertwiningMap ρ τ, LinearMap.range f.toLinearMap := by sorry
