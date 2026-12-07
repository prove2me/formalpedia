-- Prove2me | Theorems.hex_aa.hex_1a.Thm_GlobalTheory_CompanionTheory_PlaceBlocks_finprod_fib
-- name    : GlobalTheory.CompanionTheory.PlaceBlocks.finprod_fib
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:05.522484+00:00
-- url     : https://prove2.me/theorems/aa1ab48f-3b23-5182-bf49-6e58b0538ee4
-- title:
--   Place Blocks: finprod fib
-- statement:
--   The Place Blocks construction uses the finprod fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularGroup.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularGroup.lean#L40-L43

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_3a.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedSatake
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaceBlocks
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.PlaceBlocks.finprod_fib {M : Type*} [CommMonoid M] (f : PlK K → M) (v : Pl) :
    ∏ᶠ w : {w : PlK K // w.asIdeal.LiesOver v.asIdeal}, f w.1 = ∏ w ∈ fib K v, f w := by sorry
