-- Prove2me | Theorems.hex_53.hex_2d.Thm_GlobalTheory_CompanionTheory_LamUnr_isUnramifiedChar_one
-- name    : GlobalTheory.CompanionTheory.LamUnr.isUnramifiedChar_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:01.694489+00:00
-- url     : https://prove2.me/theorems/532d76fa-c085-509e-b4ad-e5c096b1e5d8
-- title:
--   Lam Unr: is Unramified Char one
-- statement:
--   The Lam Unr construction uses the is Unramified Char one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLFactorHalfNeZero.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLFactorHalfNeZero.lean#L16-L19

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorHalfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LamUnr
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GlobalTheory.CompanionTheory.LamUnr.isUnramifiedChar_one : IsUnramifiedChar (1 : Kˣ →* ℂˣ) := by sorry
