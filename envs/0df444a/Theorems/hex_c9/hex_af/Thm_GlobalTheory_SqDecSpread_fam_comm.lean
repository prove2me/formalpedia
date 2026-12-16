-- Prove2me | Theorems.hex_c9.hex_af.Thm_GlobalTheory_SqDecSpread_fam_comm
-- name    : GlobalTheory.SqDecSpread.fam_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:06:32.515295+00:00
-- url     : https://prove2.me/theorems/c9afab0f-b820-557c-95d2-bfc769cf9531
-- title:
--   Sq Dec Spread: fam comm
-- statement:
--   The Sq Dec Spread construction uses the fam comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareDecompositionDescendsToFinitelyGenerated.lean#L65-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareDecompositionDescendsToFinitelyGenerated.lean#L65-L72

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_c3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFgForallOverLbIso
import Definitions.hex_08.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LbIsoLinCombPull
import Definitions.hex_f0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PelObjectClassPrimAndIsoClosed
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareDecompositionDescendsToFinitelyGenerated
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_8d.hex_4d.Thm_GlobalTheory_PhiSpec_fam_comm
import Theorems.hex_5b.hex_e4.Thm_GlobalTheory_TwistLoc_fam_comm
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
noncomputable section
open GlobalTheory GlobalTheory.SqDecSpread
open GlobalTheory.Spread GlobalTheory.HomDescent
variable {k : Type} [Field k] (A₀ : Over (Sp k))

theorem GlobalTheory.SqDecSpread.fam_comm {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (ρ : R →ₐ[k] S) {r : ℕ}
    (β : Fin r → ((Over.pullback (spMap (algebraMap k S))).obj A₀ ⟶ (Over.pullback (spMap (algebraMap k S))).obj A₀))
    (gam : Fin r → ((Over.pullback (spMap (algebraMap k R))).obj A₀ ⟶ (Over.pullback (spMap (algebraMap k R))).obj A₀))
    (h : ∀ i, bcMap A₀.hom ρ ≫ (gam i).left ≫ pullback.fst _ _ = (β i).left ≫ pullback.fst _ _) (o : Option (Fin r)) :
    fam A₀ β o ≫ bcMap A₀.hom ρ = bcMap A₀.hom ρ ≫ fam A₀ gam o := by sorry
