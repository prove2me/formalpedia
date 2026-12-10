-- Prove2me | Theorems.hex_83.hex_3b.Thm_GlobalTheory_UPel_HT_MoritaChar0_algebraMap_injective_of_charZero
-- name    : GlobalTheory.UPel.HT.MoritaChar0.algebraMap_injective_of_charZero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:30:23.456627+00:00
-- url     : https://prove2.me/theorems/833b0122-7fc8-5052-bc46-8b2987c02628
-- title:
--   Morita Char0: algebra Map injective of char Zero
-- statement:
--   The Morita Char0 construction uses the algebra Map injective of char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorTensorOrderAlgEquivMatrixCharZero.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorTensorOrderAlgEquivMatrixCharZero.lean#L54-L63

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_23.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTensorOrderAlgEquivMatrixCharZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.MoritaChar0
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
attribute [local instance] algebraFAlgO

theorem GlobalTheory.UPel.HT.MoritaChar0.algebraMap_injective_of_charZero (K : Type) [Field K] [NumberField K] (k : Type) [Field k]
    [CharZero k] [Algebra (𝓞 K) k] : Function.Injective (algebraMap (𝓞 K) k) := by sorry
