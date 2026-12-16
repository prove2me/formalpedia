-- Prove2me | Theorems.hex_8d.hex_f3.Thm_GlobalTheory_TauLocal_firstLaw_unique
-- name    : GlobalTheory.TauLocal.firstLaw_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:15:48.435336+00:00
-- url     : https://prove2.me/theorems/8df313b3-31db-5cec-8d66-e455a4ed6a0b
-- title:
--   Tau Local: first Law unique
-- statement:
--   The Tau Local construction uses the first Law unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTauLattice.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTauLattice.lean#L21-L40

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TauLocal
variable {X U : Type} [AddCommGroup X] [CommGroup U]

theorem GlobalTheory.TauLocal.firstLaw_unique (θ : X → X → U) {I : Type} (b : Module.Basis I ℤ X) {f f' : X → U}
    (hf : ∀ a a', f (a + a') * θ a a' = f a * f a') (hf' : ∀ a a', f' (a + a') * θ a a' = f' a * f' a')
    (h : ∀ i, f (b i) = f' (b i)) : f = f' := by sorry
