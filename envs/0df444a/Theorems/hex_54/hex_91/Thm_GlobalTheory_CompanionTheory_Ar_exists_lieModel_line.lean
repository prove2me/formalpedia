-- Prove2me | Theorems.hex_54.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_exists_lieModel_line
-- name    : GlobalTheory.CompanionTheory.Ar.exists_lieModel_line
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:51:13.517952+00:00
-- url     : https://prove2.me/theorems/54918b51-ca80-4229-8f7d-f58d36f71f73
-- title:
--   Ar: exists lie Model line
-- statement:
--   The Ar construction uses the exists lie Model line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StdSmoothMvPolynomial.lean#L197-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StdSmoothMvPolynomial.lean#L197-L201

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

theorem GlobalTheory.CompanionTheory.Ar.exists_lieModel_line :
    ∃ (G : Over (Spec (CommRingCat.of ℤ))) (_ : GrpObj G) (_ : IsCommMonObj G),
      SmoothOfRelativeDimension 1 G.hom ∧ ∀ (R : Type) [CommRing R]
        (x : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℤ)), Nonempty (LieModel G x R) := by sorry
