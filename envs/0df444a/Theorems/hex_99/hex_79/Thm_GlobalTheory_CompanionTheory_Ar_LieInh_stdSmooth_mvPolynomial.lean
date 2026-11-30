-- Prove2me | Theorems.hex_99.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_LieInh_stdSmooth_mvPolynomial
-- name    : GlobalTheory.CompanionTheory.Ar.LieInh.stdSmooth_mvPolynomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:56:59.648993+00:00
-- url     : https://prove2.me/theorems/99799502-f622-493b-9f6e-a0ed972260c5
-- title:
--   Lie Inh: std Smooth mv Polynomial
-- statement:
--   The Lie Inh construction uses the std Smooth mv Polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StdSmoothMvPolynomial.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StdSmoothMvPolynomial.lean#L12-L27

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieInh
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.LieInh.stdSmooth_mvPolynomial (R : Type) [CommRing R] (n : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension n R (MvPolynomial (Fin n) R) := by sorry
