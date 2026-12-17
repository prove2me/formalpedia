-- Prove2me | Theorems.hex_54.hex_99.Thm_GlobalTheory_SharpFiniteTh_finite_sharpOver
-- name    : GlobalTheory.SharpFiniteTh.finite_sharpOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:32:40.482866+00:00
-- url     : https://prove2.me/theorems/549911d1-ca9a-5fb3-ab6f-8d857d2bcf23
-- title:
--   Sharp Finite Th: finite sharp Over
-- statement:
--   The Sharp Finite Th construction uses the finite sharp Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSiegelPointsE8ThetaPower.lean#L24-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSiegelPointsE8ThetaPower.lean#L24-L92

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_1d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsCycAway
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIffEighthPowerPullback
import Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectEighthPowerPrincipalSiegel
import Definitions.hex_fa.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisedE8ThetaPowerOverModuli
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_20.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLevelLoweringQuotientRepresentsReduced
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_ef.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelPrincipalSiegelAlgClosedStatement
import Definitions.hex_be.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerE8BundleIsoOfPrincipalSiegelIsoStatement
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsFiniteOfPolarisedAVIsoAlgClosedStatement
import Definitions.hex_12.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSiegelPointsE8ThetaPower
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SharpFiniteTh
open GlobalTheory.SiegLev GlobalTheory.SiegLevCalc GlobalTheory.SiegelPullComp GlobalTheory.SiegelPull

theorem GlobalTheory.SharpFiniteTh.finite_sharpOver : ∀ (g n : ℕ), 2 ≤ n → ∀ (F : SFam g n (zetaAway n)) (W : Matrix (Fin 8) (Fin 8) ℤ), IsE8 W → ∀ (K : Type) [Field K] [IsAlgClosed K] (Q : PolAV (Sp K)), Set.Finite {y : Sp K ⟶ F.X | GlobalTheory.Poinc.SharpOver F W Q y} := by sorry
