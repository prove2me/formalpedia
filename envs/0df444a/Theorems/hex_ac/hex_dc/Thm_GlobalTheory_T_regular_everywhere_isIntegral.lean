-- Prove2me | Theorems.hex_ac.hex_dc.Thm_GlobalTheory_T_regular_everywhere_isIntegral
-- name    : GlobalTheory.T.regular_everywhere_isIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:33:00.935603+00:00
-- url     : https://prove2.me/theorems/acdc996f-1b80-4463-a19f-dcd46a20d4e2
-- title:
--   T: regular everywhere is Integral
-- statement:
--   The T construction uses the regular everywhere is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RegularEverywhereIsIntegralStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RegularEverywhereIsIntegralStatement.lean#L6-L7

import Mathlib
import Definitions.hex_db.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularEverywhereIsIntegral
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_e3.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularEverywhereIsIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.regular_everywhere_isIntegral : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (O : Type) [CommRing O] [IsDomain O] [Algebra O Ω] (s : X ⟶ Spec (CommRingCat.of O)) [IsProper s], ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)) → Function.Injective (algebraMap O Ω) → IsCptGen ξ → ∀ a : Ω, ((∀ p : Cpt ξ, a ∈ regAt ξ p) → IsIntegral O a) ∧ ((∀ p ∈ genFibre O ξ, a ∈ regAt ξ p) → IsAlgebraic O a) := by sorry
