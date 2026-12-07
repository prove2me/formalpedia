-- Prove2me | Theorems.hex_72.hex_7e.Thm_GlobalTheory_HeckePointIdent_mark_keep
-- name    : GlobalTheory.HeckePointIdent.mark_keep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:31:09.052035+00:00
-- url     : https://prove2.me/theorems/727e6749-08c2-5e93-b2ad-58ddffc71fdf
-- title:
--   Hecke Point Ident: mark keep
-- statement:
--   The Hecke Point Ident construction uses the mark keep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCosetFrBorOfLift.lean#L147-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCosetFrBorOfLift.lean#L147-L213

import Mathlib
import Definitions.hex_bf.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetOfSelfDual
import Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKerLatticeBounds
import Definitions.hex_aa.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSimilitudeTriangularPeriodsOfHeckePoint
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceOverTypePrimeDividesOrConjugate
import Definitions.hex_39.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOver
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_0d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReductionTrivialOfConjugatePlaceSelfDual
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
import Definitions.hex_66.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfDepthValuations
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetFrBorOfLift
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckePointIdent
set_option maxHeartbeats 800000

theorem GlobalTheory.HeckePointIdent.mark_keep {D : D7} (V : HSp D) {e : AE D} {P : Pl D.host.E} (he : Formalism.L2.NTheta.IsIdemAt e P)
    {a a₀ : GA D V} (ha : SuppAt e V a₀) {M p p' : ℕ} (hp : (p : 𝓞 D.host.E) ∈ P.asIdeal) (hpp : p * p' ≡ 1 [MOD M])
    (hκ : ∀ z ∈ latHat V, ∃ y ∈ latHat V, (finHom V (a⁻¹ * a₀)).1.mulVec z - z = M • y) (g : GA D V)
    (hlat : latG V (g * a₀) = latG V (g * a)) (hincl : ∀ v ∈ latG V g, p • v ∈ latG V (g * a))
    (y x w : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E) (hy : y ∈ latGHat V 1)
    (hx : ∃ x₁ ∈ latGHat V g, x - (finHom V g).1 *ᵥ y = M • x₁)
    (hw : ∃ w₁ ∈ latGHat V (g * a), w - (finHom V (g * a)).1 *ᵥ y = M • w₁) :
    ∃ s ∈ latGHat V (g * a), w - (p * p') • x = M • s := by sorry
