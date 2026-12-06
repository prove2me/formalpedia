-- Prove2me | Theorems.hex_4e.hex_05.Thm_GlobalTheory_HodgeTateLevel_exists_lift_near_unit
-- name    : GlobalTheory.HodgeTateLevel.exists_lift_near_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:28:12.450348+00:00
-- url     : https://prove2.me/theorems/4e05683a-958e-5226-8ffa-6c2fc6429c57
-- title:
--   Hodge Tate Level: exists lift near unit
-- statement:
--   The Hodge Tate Level construction uses the exists lift near unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelReductionHolds.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelReductionHolds.lean#L52-L60

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMap
import Definitions.hex_52.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelReductionHolds
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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

theorem GlobalTheory.HodgeTateLevel.exists_lift_near_unit {O : Type} [CommRing O] {G : Over (Sp O)} [GrpObj G] {N : ℕ} {H : Over (Sp O)}
    {j : H ⟶ torsion G N} (hj : IsOpenFiniteFlatSubgroup G N j) {R : Type} [CommRing R] [Algebra O R]
    (I : Ideal R) (hI : IsNilpotent I) (g : specO O R ⟶ G) (hg : g ^ N = 1)
    (h1 : ptMap (Ideal.Quotient.mkₐ O I) ≫ g = 1) : ∃ w : specO O R ⟶ H, w ≫ j ≫ torsion.ι G N = g := by sorry
