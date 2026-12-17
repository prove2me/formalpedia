-- Prove2me | Theorems.hex_9f.hex_65.Thm_GlobalTheory_GoodRedTorsion_card_le_of_fibres
-- name    : GlobalTheory.GoodRedTorsion.card_le_of_fibres
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:50:02.63928+00:00
-- url     : https://prove2.me/theorems/9f65b05d-1f62-5e89-ac55-db5c68526283
-- title:
--   Good Red Torsion: card le of fibres
-- statement:
--   The Good Red Torsion construction uses the card le of fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGoodReductionOfManyRationalTorsionPoints.lean#L31-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGoodReductionOfManyRationalTorsionPoints.lean#L31-L50

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_de.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeutralGroupModel
import Definitions.hex_e0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOneOfPowOfClosedPoint
import Definitions.hex_94.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianReductionAlongIsogenyStrictHenselian
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_6c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfSmConnOfIsProperStatement
import Definitions.hex_94.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosedStatement
import Definitions.hex_4f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperOfInfinitelyManyLargeTorsionCountsStatement
import Definitions.hex_be.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIsProjectiveOverRingByChartsStatement
import Definitions.hex_9c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperSmoothConnGroupSchemeDvrOfProperFibresStatement
import Definitions.hex_0a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGoodReductionOfManyRationalTorsionPoints
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodRedTorsion

theorem GlobalTheory.GoodRedTorsion.card_le_of_fibres {M N : Type} [CommGroup M] [DecidableEq N] (TF : Finset M) (m c B : ℕ)
    (hT : ∀ a ∈ TF, a ^ m = 1) (F : M → N)
    (hF : ∀ a ∈ TF, ∀ b ∈ TF, F a = F b → a ^ c = b ^ c)
    (hfin : {x : M | x ^ Nat.gcd m c = 1}.Finite) (hB : {x : M | x ^ Nat.gcd m c = 1}.ncard ≤ B) :
    TF.card ≤ B * (TF.image F).card := by sorry
