-- Prove2me | Theorems.hex_9a.hex_4e.Thm_GlobalTheory_OpenOmega_ptInj_of_isOpenNearZero
-- name    : GlobalTheory.OpenOmega.ptInj_of_isOpenNearZero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:32:00.274618+00:00
-- url     : https://prove2.me/theorems/9a4e435a-44de-5683-9871-f2aa5fc8217e
-- title:
--   Open Omega: pt Inj of is Open Near Zero
-- statement:
--   The Open Omega construction uses the pt Inj of is Open Near Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointsInjectiveOpenNearZero.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointsInjectiveOpenNearZero.lean#L28-L33

import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_c8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqZeroPointEqOfCotangentFormEq
import Definitions.hex_44.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsInjectiveOpenNearZero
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.OpenOmega
open GlobalTheory GlobalTheory.OpenOmega

theorem GlobalTheory.OpenOmega.ptInj_of_isOpenNearZero (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G]
    (GG : PDivGroup p R) (θ : TorsionMap G GG) (h : θ.IsOpenNearZero) (n : ℕ) : PtInj θ n := by sorry
