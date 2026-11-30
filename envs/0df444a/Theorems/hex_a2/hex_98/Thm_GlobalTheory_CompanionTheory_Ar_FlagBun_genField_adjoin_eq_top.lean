-- Prove2me | Theorems.hex_a2.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_genField_adjoin_eq_top
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.genField_adjoin_eq_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:59.591041+00:00
-- url     : https://prove2.me/theorems/a2984f19-ecb1-52e5-a6ba-247fb6c075f4
-- title:
--   Flag Bun: gen Field adjoin eq top
-- statement:
--   The Flag Bun construction uses the gen Field adjoin eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFlagOverGenericField.lean#L31-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFlagOverGenericField.lean#L31-L60

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_61.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagOverGenericField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {S : Type} {r : S → ℕ}

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.genField_adjoin_eq_top :
    IntermediateField.adjoin Ω
      (Set.range fun q : Σ σ, Fin (r σ) × Fin (r σ) => genU Ω r q.1 q.2.1 q.2.2) = ⊤ := by sorry
