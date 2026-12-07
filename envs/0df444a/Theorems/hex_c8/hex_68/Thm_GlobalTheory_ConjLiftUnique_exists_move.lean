-- Prove2me | Theorems.hex_c8.hex_68.Thm_GlobalTheory_ConjLiftUnique_exists_move
-- name    : GlobalTheory.ConjLiftUnique.exists_move
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:06:59.585243+00:00
-- url     : https://prove2.me/theorems/c868ba7e-2c6b-5c33-a4ed-305622886d8b
-- title:
--   Conj Lift Unique: exists move
-- statement:
--   The Conj Lift Unique construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftUniqueUpToUnit.lean#L212-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftUniqueUpToUnit.lean#L212-L259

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
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_DefLift_AllPlus_cart
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart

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

theorem GlobalTheory.ConjLiftUnique.exists_move (hω : IsWeilDatumO ψ V W χV χW ω) (hθ : IsInfFam θ) (kV : V.SigOK) (kW : W.SigOK)
    (hV : ∀ τ, IsCartanInv (gramAt D V τ) 1) (h1 : LowSm M) (h2 : GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicLowestType.LowIrr M) {c : CoefA V}
    {F : LowT M →ₗ[ℂ] c.W →ₗ[ℂ] thetaSub ψ V W} (hF : Eqv θ ω F) {f : WO V W → ℂ} (hf : IsThetaFunO ψ V W f)
    (hv : ∀ τ, IsFockVacAt (heisO ψ V W) θ τ (cplxO 1 (cart M τ)) f)
    {BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ} {B B' : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ}
    {p : D.what₂.Tau → ℕ} (hB : ∀ τ, IsONBasis (gramAt D W τ) (cart M τ) (B τ) (p τ))
    (hB' : ∀ τ, IsONBasis (gramAt D W τ) (cart M τ) (B' τ) (p τ)) (Δ : PolF D W.rank V.rank) {v : ∀ ρ, lowT M ρ}
    (hn : ∀ ρ, ‖v ρ‖ = 1) {w : c.W}
    (he : (F (PiTensorProduct.tprod ℂ v) w).1 = pureTensorO ψ θ V W (fun _ => 1) (cart M) BV B f Δ) :
    ∃ (v' : ∀ ρ, lowT M ρ) (l : ℂ), (∀ ρ, ‖v' ρ‖ = 1) ∧ ‖l‖ = 1 ∧
      (F (PiTensorProduct.tprod ℂ v') w).1 = l • pureTensorO ψ θ V W (fun _ => 1) (cart M) BV B' f Δ := by sorry
