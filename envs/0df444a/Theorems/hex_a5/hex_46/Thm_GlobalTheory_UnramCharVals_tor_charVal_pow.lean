-- Prove2me | Theorems.hex_a5.hex_46.Thm_GlobalTheory_UnramCharVals_tor_charVal_pow
-- name    : GlobalTheory.UnramCharVals.tor_charVal_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:54:55.000163+00:00
-- url     : https://prove2.me/theorems/a546ba74-db6f-5fd2-9e3d-15c53df52963
-- title:
--   Unram Char Vals: tor char Val pow
-- statement:
--   The Unram Char Vals construction uses the tor char Val pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPairsFixedOverUnramifiedExtension.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPairsFixedOverUnramifiedExtension.lean#L28-L42

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramSub
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
import Definitions.hex_67.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionPointFixedOfChartValuesFixedStatement
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionPointCharacterValuesFixedLocalStatement
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiValueIsUnitOfPsiUnitOnLocalRingStatement
import Definitions.hex_63.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientPointCharacterValuePowIsUnitStatement
import Definitions.hex_a0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteKTorsionAbelianPartAlgClosedStatement
import Definitions.hex_61.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientPointsFiniteRepresentativesStatement
import Definitions.hex_d7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedDvrAdjoiningUnitRootsStatement
import Definitions.hex_0e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairsFixedOverUnramifiedExtension
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.UnramCharVals
attribute [local instance] GlobalTheory.TorusExt.gtGroup
open ReciprocityTheory.ChartRestriction.G.DVR

theorem GlobalTheory.UnramCharVals.tor_charVal_pow : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (F : Type) [Field F] [Algebra (FractionRing R) F] (t : GtPtF D F) (k : ℕ), t.b = 1 → (letI := GlobalTheory.TorusExt.gtGroup D F; k • t = 0) → ∀ (J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι), Good D.P.L (Z := (TF (R := R) F).left) (closedPoint F) J → ∀ χ, (GlobalTheory.BXOf.sig F (GlobalTheory.TorusExt.charVal t χ (closedPoint F) J) : F) ^ k = 1 := by sorry
