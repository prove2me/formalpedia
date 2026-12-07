-- Prove2me | Theorems.hex_c2.hex_00.Thm_GlobalTheory_TrueGeo_HtTwist_sum_mk
-- name    : GlobalTheory.TrueGeo.HtTwist.sum_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:46:38.943767+00:00
-- url     : https://prove2.me/theorems/c2008022-6c33-5d96-bf9e-7752b2b670d8
-- title:
--   Ht Twist: sum mk
-- statement:
--   The Ht Twist construction uses the sum mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumSubConst.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumSubConst.lean#L57-L63

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePlacesLgNeZero
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HtTwist

theorem GlobalTheory.TrueGeo.HtTwist.sum_mk {F : Type} [Field F] [NumberField F] (c : InfinitePlace F → ℝ) :
    ∑ σ : F →+* ℂ, c (InfinitePlace.mk σ) = ∑ v : InfinitePlace F, (v.mult : ℝ) * c v := by sorry
