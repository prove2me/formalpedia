-- Prove2me | Theorems.hex_5a.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_FlagConst_exists_C_eq_of_isAlgebraic
-- name    : GlobalTheory.CompanionTheory.Ar.FlagConst.exists_C_eq_of_isAlgebraic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:09:01.233261+00:00
-- url     : https://prove2.me/theorems/5ad3b5d8-6d29-5ee2-95a7-c855a46e5470
-- title:
--   Flag Const: exists C eq of is Algebraic
-- statement:
--   The Flag Const construction uses the exists C eq of is Algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicConstantsInRange.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicConstantsInRange.lean#L12-L19

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_0a.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicConstantsInRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.FlagConst.exists_C_eq_of_isAlgebraic {k I : Type} [Field k] (P : MvPolynomial I k) (h : IsAlgebraic k P) :
    ∃ p : k, MvPolynomial.C p = P := by sorry
