-- Prove2me | Theorems.hex_a4.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_finite_codim_one_zero_set_and_exists
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.finite_codim_one_zero_set_and_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:46:41.097827+00:00
-- url     : https://prove2.me/theorems/a4fd6f97-592f-4812-820b-2f3f7e2c9497
-- title:
--   Flat: finite codim one zero set and exists
-- statement:
--   The Flat construction uses the finite codim one zero set and exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SurjectiveOfDualHomomorphismKernelKilled.lean#L60-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SurjectiveOfDualHomomorphismKernelKilled.lean#L60-L100

import Mathlib
import Definitions.hex_aa.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveOfDualHomomorphismKernelKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.finite_codim_one_zero_set_and_exists :
    ∀ (Z : Scheme.{0}) [IsIntegral Z] [IsNoetherian Z] (ϖ : Γ(Z, ⊤)), ϖ ≠ 0 →
      {x : Z | x ∉ Z.basicOpen ϖ ∧ ringKrullDim (Z.presheaf.stalk x) = 1}.Finite ∧
      ∀ y : Z, y ∉ Z.basicOpen ϖ →
        ∃ x : Z, x ∉ Z.basicOpen ϖ ∧ ringKrullDim (Z.presheaf.stalk x) = 1 ∧
          y ∈ closure {x} := by sorry
