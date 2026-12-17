-- Prove2me | Theorems.hex_8b.hex_12.Thm_GlobalTheory_Poinc_SharpIdent_exists_iso_pow
-- name    : GlobalTheory.Poinc.SharpIdent.exists_iso_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:40:37.588089+00:00
-- url     : https://prove2.me/theorems/8b122f7a-cdb9-5c96-bb1e-534627a4a362
-- title:
--   Sharp Ident: exists iso pow
-- statement:
--   The Sharp Ident construction uses the exists iso pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftCompSquare.lean#L40-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftCompSquare.lean#L40-L75

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_d5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FinrankOfExpBij
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_ff.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPowPolAVPowPolOf
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NonemptyTorusExtensionOfIsPowGrp
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_9f.hex_19.Def_Development_AbelianVarietyTheory_Counterexamples_UniformisationSurvey_BoxCubicalUnconditional
import Definitions.hex_88.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftCompSquare
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.SharpIdent

theorem GlobalTheory.Poinc.SharpIdent.exists_iso_pow : ∀ (g n : ℕ) (o : Type) [CommRing o] (ζ : o) (F : SFam g n ζ) (W : Matrix (Fin 8) (Fin 8) ℤ) (T : Trait F)
    (P : PolAV (Sp (FractionRing T.V))), SharpOver F W P T.y → ∀ (A8 : PolAV (Sp (FractionRing T.V)))
    (pA : IsPowPolAV A8 T.A 8), ∃ φ : P.A ≅ A8.A, IsMonHom φ.hom ∧
      LBIso P.L (LB.LinComb (abelian₂ T.A.A T.A.L) (K := Fin 8 × Fin 8)
        (fun ab => (lift (φ.hom ≫ pA.pr ab.1) (φ.hom ≫ pA.pr ab.2)).left) (fun ab => W ab.1 ab.2)) := by sorry
