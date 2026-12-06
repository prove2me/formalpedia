-- Prove2me | Theorems.hex_54.hex_48.Thm_GlobalTheory_Core_Rk_NegOrbit_apply_out_rmul
-- name    : GlobalTheory.Core.Rk.NegOrbit.apply_out_rmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:15:50.768178+00:00
-- url     : https://prove2.me/theorems/544881eb-772a-5c81-bf61-19c4f6aaa19e
-- title:
--   Neg Orbit: apply out rmul
-- statement:
--   The Neg Orbit construction uses the apply out rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingIntegralNegligibleOrbitsEqZeroCuspForm.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingIntegralNegligibleOrbitsEqZeroCuspForm.lean#L65-L69

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_6c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualCFrameLat
import Definitions.hex_4c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumSetIntegralFundamentalDomainEqZeroByOrbits
import Definitions.hex_ad.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingNegligibleOrbitUnfoldedIntegralEqZeroStatement
import Definitions.hex_c8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingIntegralNegligibleOrbitsEqZeroCuspForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.NegOrbit
open GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary
variable {D : D7} (V : HSp D)
variable {V}

theorem GlobalTheory.Core.Rk.NegOrbit.apply_out_rmul {a : GL (Fin V.rank) (AE D)} {μ : (AE D)ˣ →* Circle} (hμ : IsHeckeChar D μ) {s : ℂ}
    {φ : GA D (dblSp V) → ℂ} (hφ : φ ∈ degPS V a μ s) (q : SiegelCosets V) (g : GQ (dblSp V)) (y : GA D (dblSp V)) :
    φ ((((rmul _ g q).out : GQ (dblSp V)) : GA D (dblSp V)) * y) = φ ((q.out : GQ (dblSp V)) * g * y) := by sorry
