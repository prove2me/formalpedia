-- Prove2me | Theorems.hex_aa.hex_af.Thm_GlobalTheory_NilThickIso_isNilpotent_ker_appTop_spMap
-- name    : GlobalTheory.NilThickIso.isNilpotent_ker_appTop_spMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:09:30.380673+00:00
-- url     : https://prove2.me/theorems/aaaf60bf-0e46-5de1-a7bb-a17b6f779f1d
-- title:
--   Nil Thick Iso: is Nilpotent ker app Top sp Map
-- statement:
--   The Nil Thick Iso construction uses the is Nilpotent ker app Top sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoOfFlatPullbackReduction.lean#L27-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoOfFlatPullbackReduction.lean#L27-L49

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_d9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfIsAffinePullbackQuotientOfIsNilpotent
import Definitions.hex_06.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfFlatPullbackReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
open CategoryTheory.Limits
open scoped TensorProduct
open GlobalTheory GlobalTheory.NilThickIso

theorem GlobalTheory.NilThickIso.isNilpotent_ker_appTop_spMap {R R₀ : Type} [CommRing R] [CommRing R₀] (π : R →+* R₀)
    (hn : IsNilpotent (RingHom.ker π)) : IsNilpotent (RingHom.ker (spMap π).appTop.hom) := by sorry
