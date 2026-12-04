-- Prove2me | Theorems.hex_94.hex_2d.Thm_GlobalTheory_LFCompare_rhoVr_unitary
-- name    : GlobalTheory.LFCompare.rhoVr_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:17:25.972781+00:00
-- url     : https://prove2.me/theorems/942dbf92-2853-5019-960b-954a72cd57c0
-- title:
--   LFCompare: rho Vr unitary
-- statement:
--   The LFCompare construction uses the rho Vr unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIoLFRecIff.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIoLFRecIff.lean#L60-L70

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIoLFRecIff
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
open GlobalTheory GlobalTheory.LFCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] (emb : ι → E →+* K) (lam : ι → DomWeight n)

theorem GlobalTheory.LFCompare.rhoVr_unitary (γ : Matrix (Fin n) (Fin n) E) (h : γᴴ * γ = 1) (v : VV K lam) :
    ((rhoVr emb lam (uGL γ h) v : VV K lam) : Pol K ι n) =
      (∏ τ, emb τ γ.det ^ (-(lam τ).detShift)) • Formalism.GradedWeylDivisibility.blockAct K (fun τ => γᴴ.map (emb τ)) (v : Pol K ι n) := by sorry
