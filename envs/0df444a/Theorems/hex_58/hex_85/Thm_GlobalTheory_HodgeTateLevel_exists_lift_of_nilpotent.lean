-- Prove2me | Theorems.hex_58.hex_85.Thm_GlobalTheory_HodgeTateLevel_exists_lift_of_nilpotent
-- name    : GlobalTheory.HodgeTateLevel.exists_lift_of_nilpotent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:28:10.504742+00:00
-- url     : https://prove2.me/theorems/58854fd7-981a-5756-a197-5354bc855dda
-- title:
--   Hodge Tate Level: exists lift of nilpotent
-- statement:
--   The Hodge Tate Level construction uses the exists lift of nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelReductionHolds.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelReductionHolds.lean#L23-L42

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMap
import Definitions.hex_52.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelReductionHolds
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HodgeTateLevel
open GlobalTheory.KernelNoTorsion GlobalTheory.TangentPow GlobalTheory.TorsionCharacter GlobalTheory.HTLat.OmegaRank GlobalTheory.GmPoints
open GlobalTheory.CompHt.FormalChar GlobalTheory.RaynaudTorsionMap GlobalTheory.HodgeTateImage

theorem GlobalTheory.HodgeTateLevel.exists_lift_of_nilpotent {O : Type} [CommRing O] {H Y : Over (Sp O)} (j : H ⟶ Y) [IsOpenImmersion j.left]
    {R : Type} [CommRing R] [Algebra O R] (I : Ideal R) (hI : IsNilpotent I) (g : specO O R ⟶ Y)
    (z : specO O (R ⧸ I) ⟶ H) (hz : z ≫ j = ptMap (Ideal.Quotient.mkₐ O I) ≫ g) :
    ∃ w : specO O R ⟶ H, w ≫ j = g := by sorry
