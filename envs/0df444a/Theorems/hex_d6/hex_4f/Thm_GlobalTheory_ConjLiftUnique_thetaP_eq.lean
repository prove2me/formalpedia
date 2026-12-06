-- Prove2me | Theorems.hex_d6.hex_4f.Thm_GlobalTheory_ConjLiftUnique_thetaP_eq
-- name    : GlobalTheory.ConjLiftUnique.thetaP_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:24:37.575873+00:00
-- url     : https://prove2.me/theorems/d64fbfbf-adad-59be-a401-729a49cd2754
-- title:
--   Conj Lift Unique: theta P eq
-- statement:
--   The Conj Lift Unique construction uses the theta P eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftUniqueUpToUnit.lean#L366-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftUniqueUpToUnit.lean#L366-L377

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormEqMulInner
import Definitions.hex_75.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolShapeOfOverK
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFormsRescale
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulConjSelf
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_98.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryRealPointsActFockSubstitution
import Definitions.hex_dc.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumUniqueAll
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_ea.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftUniqueUpToUnit
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjLiftUnique
open Matrix Formalism.MainNotions.S
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {χV χW : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {S : D.what₂.Tau → SPar} {M : DSModel W S}

theorem GlobalTheory.ConjLiftUnique.thetaP_eq {ω' : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {c c' : CoefA V} {P T : Type} [AddCommGroup P]
    [Module ℂ P] [AddCommGroup T] [Module ℂ T] {pt pt' : P → WO V W → ℂ} {io : T →ₗ[ℂ] c.W →ₗ[ℂ] P}
    {io' : T →ₗ[ℂ] c'.W →ₗ[ℂ] P} (hu : ∀ p x, ω' p (pt' x) = ω p (pt' x)) (Φ : c.W → c'.W) {κ : ℂ}
    (hk : ∀ x w, pt' (io' x (Φ w)) = κ • pt (io x w)) {ν : Measure (GA D V)} {𝓕 : Set (GA D V)}
    {B : Submodule ℂ (GA D V → c.W)} {B' : Submodule ℂ (GA D V → c'.W)} {th : B →ₗ[ℂ] (T →ₗ[ℂ] (GA D W → ℂ))}
    {th' : B' →ₗ[ℂ] (T →ₗ[ℂ] (GA D W → ℂ))} (h : Lift.IsThetaP ν 𝓕 (fun g h φ => thetaKO ω h g φ) pt io B th)
    (h' : Lift.IsThetaP ν 𝓕 (fun g h φ => thetaKO ω' h g φ) pt' io' B' th') (y : B) (y' : B')
    (hy : ∀ h, y'.1 h = Φ (y.1 h)) (v : T) : th' y' v = κ • th y v := by sorry
