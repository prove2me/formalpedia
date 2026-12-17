-- Prove2me | Theorems.hex_a9.hex_fd.Thm_GlobalTheory_UPoinc_ULift_psiQ
-- name    : GlobalTheory.UPoinc.ULift.psiQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:13:11.328479+00:00
-- url     : https://prove2.me/theorems/a9fdc6be-9915-500b-94a0-914a948d893b
-- title:
--   ULift: psi Q
-- statement:
--   The ULift construction uses the psi Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryTraitLabelsExtendToDeeperLevel.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryTraitLabelsExtendToDeeperLevel.lean#L23-L25

import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Mathlib
import Definitions.hex_06.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelTorsionLabelsExist
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_ee.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DeltaIsGreatest
import Definitions.hex_12.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaTorsionPreimageUniformisedModel
import Definitions.hex_3c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPointRescaleSameTorsionPoint
import Definitions.hex_7f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedModelTransportDeeperUnitarySetupStatement
import Definitions.hex_85.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsExtendToDeeperLevel
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ULift

theorem GlobalTheory.UPoinc.ULift.psiQ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀) (l : u.Lab) (q : u.D.toPre.X → ℝ) (hq : ∀ χ, u.PsiNorm χ (Real.exp (-q χ))) (χ : u.D.toPre.X) : l.q χ = q χ := by sorry
