-- Prove2me | Theorems.hex_b2.hex_a4.Thm_GlobalTheory_CobEdges_sumElim_zero_right
-- name    : GlobalTheory.CobEdges.sumElim_zero_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:07:07.081937+00:00
-- url     : https://prove2.me/theorems/b2a4d44d-9d00-5122-8d2f-6095d414c443
-- title:
--   Cob Edges: sum Elim zero right
-- statement:
--   The Cob Edges construction uses the sum Elim zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L129-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L129-L141

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}

theorem GlobalTheory.CobEdges.sumElim_zero_right (a : Fin d →₀ ℕ) :
    Finsupp.sumElim a (0 : Fin d →₀ ℕ) =
      Finsupp.embDomain (Function.Embedding.inl : Fin d ↪ Fin d ⊕ Fin d) a := by sorry
