-- Prove2me | Theorems.hex_97.hex_bb.Thm_GlobalTheory_CompIdem_exists_index
-- name    : GlobalTheory.CompIdem.exists_index
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:48:58.334168+00:00
-- url     : https://prove2.me/theorems/97bb49a7-4bb2-563f-b6e1-6000c8259679
-- title:
--   Comp Idem: exists index
-- statement:
--   The Comp Idem construction uses the exists index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIdempotentSectionFamily.lean#L333-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIdempotentSectionFamily.lean#L333-L352

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_04.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralRatZetaOfCoeff
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfRatPoint
import Definitions.hex_7a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueEqUnitSmoothConnectedBase
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.CompIdem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.CompIdem.exists_index {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)} (F : FamilyUnif Xo σ ty) :
    ∃ t : (Sp ℂ ⟶ Xo.X) → ℕ, (∀ i P, IsPeriod (F.Di i) ty P → t (F.u i P) = i) ∧
      ∀ (m : ℕ) (B : Set (Fin m → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ Xo.X)), IsOpen B →
        (∀ b ∈ B, y b ≫ Xo.s = spMap σ) → IsHolTo B y → ContinuousOn (fun b => t (y b)) B := by sorry
