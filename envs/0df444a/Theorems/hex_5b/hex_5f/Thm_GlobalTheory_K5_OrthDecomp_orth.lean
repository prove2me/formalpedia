-- Prove2me | Theorems.hex_5b.hex_5f.Thm_GlobalTheory_K5_OrthDecomp_orth
-- name    : GlobalTheory.K5.OrthDecomp.orth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:04:44.073382+00:00
-- url     : https://prove2.me/theorems/5b5f4555-4f5b-4817-9372-91e617cbc2aa
-- title:
--   Orth Decomp: orth
-- statement:
--   The Orth Decomp construction uses the orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralCoeffsOfGeometricFixedQExpansion.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralCoeffsOfGeometricFixedQExpansion.lean#L9-L12

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_5e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerParameterPowersOrthogonalGeometricInvariant
import Definitions.hex_a5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralCoeffsOfGeometricFixedQExpansion
import Theorems.hex_49.hex_14.Thm_GlobalTheory_K5_Orth_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OrthDecomp

theorem GlobalTheory.K5.OrthDecomp.orth : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ (T : Tower p Ω) (N : ℕ) (c : ℕ → Ω), (∀ j, ∀ g ∈ Ggeo p Ω, g (c j) = c j) →
      IsInt p (∑ j ∈ Finset.range (p ^ N), c j * T.qq N ^ j) → ∀ j < p ^ N, IsInt p (c j) := by sorry
