-- Prove2me | Theorems.hex_af.hex_b6.Thm_GlobalTheory_PowE8_exists_cp_evenOn
-- name    : GlobalTheory.PowE8.exists_cp_evenOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:11:03.670591+00:00
-- url     : https://prove2.me/theorems/afb64ee8-9246-5876-be9a-d26ca15b990a
-- title:
--   Pow E8: exists cp even On
-- statement:
--   The Pow E8 construction uses the exists cp even On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/E8CubicalEvenPolarization.lean#L30-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/E8CubicalEvenPolarization.lean#L30-L67

import Mathlib
import Definitions.hex_bc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8LB
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_31.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalStructureE8PowerStatement
import Definitions.hex_75.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8PowerBundleHypothesis
import Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCpEvenOn
import Definitions.hex_54.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UniformisationPowerWithoutExpansion
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_ff.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPowPolAVPowPolOf
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveCubeBaseChange
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NonemptyTorusExtensionOfIsPowGrp
import Definitions.hex_ef.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8CubicalEvenPolarization
import Theorems.hex_93.hex_63.Thm_GlobalTheory_Mum_PrimCube_exists_cp_evenOn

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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PowE8
set_option maxHeartbeats 2000000

theorem GlobalTheory.PowE8.exists_cp_evenOn : Laws → Laws2 → GlobalTheory.LN.Ega → ∀ (V₁ : Type) [CommRing V₁] [IsDomain V₁] [IsLocalRing V₁], IsCN V₁ → ∀ (D₀ : DegData V₁ (maximalIdeal V₁)) (G₀ : Over (Sp V₁)) [GrpObj G₀] [IsCommMonObj G₀] (A₀ : PolAV (Sp (FractionRing V₁))) (U₀ : Unif (maximalIdeal V₁) D₀ A₀ G₀), IsSemiAbelian G₀ → ∀ W : Matrix (Fin 8) (Fin 8) ℤ, IsE8 W → ∃ Pc : GlobalTheory.UU.CP (powObj G₀ 8), Pc.L.L = GlobalTheory.PowE8.e8LB G₀ U₀.LG.L W ∧ GlobalTheory.Mum.EvenOn Pc := by sorry
