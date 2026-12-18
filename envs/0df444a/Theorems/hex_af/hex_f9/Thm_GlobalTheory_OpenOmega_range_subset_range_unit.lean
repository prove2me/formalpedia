-- Prove2me | Theorems.hex_af.hex_f9.Thm_GlobalTheory_OpenOmega_range_subset_range_unit
-- name    : GlobalTheory.OpenOmega.range_subset_range_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:35:29.460179+00:00
-- url     : https://prove2.me/theorems/aff9d2ed-cf81-5869-9de5-786215d51c3e
-- title:
--   Open Omega: range subset range unit
-- statement:
--   The Open Omega construction uses the range subset range unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointsInjectiveOpenNearZero.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointsInjectiveOpenNearZero.lean#L19-L26

import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_c8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqZeroPointEqOfCotangentFormEq
import Definitions.hex_44.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsInjectiveOpenNearZero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.OpenOmega.range_subset_range_unit {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {M : Type} [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (z : SpAlg R (TrivSqZeroExt R M) ⟶ G)
    (hz : zeroSec R M ≫ z = η[G]) : Set.range z.left ⊆ Set.range η[G].left := by sorry
