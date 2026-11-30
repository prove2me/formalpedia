-- Prove2me | Theorems.hex_d1.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_fderiv_cj
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeConj.fderiv_cj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:09:42.10639+00:00
-- url     : https://prove2.me/theorems/d1cd668c-4316-59d1-a545-92490be56449
-- title:
--   Hodge Conj: fderiv cj
-- statement:
--   The Hodge Conj construction uses the fderiv cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L302-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L302-L310

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeConj
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.HodgeConj.fderiv_cj (u : HolUnif A L g) (U : A.left.Opens) (f : Γ(A.left, U)) (a : Fin g → ℂ) :
    fderiv ℂ (fun z => valAt' (pc (u.ex (star z))).left U f) 0 (star a) =
      starRingEnd ℂ (fderiv ℂ (fun z => valAt' (u.ex z).left U f) 0 a) := by sorry
