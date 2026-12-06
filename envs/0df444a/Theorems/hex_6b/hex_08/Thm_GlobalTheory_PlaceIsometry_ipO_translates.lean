-- Prove2me | Theorems.hex_6b.hex_08.Thm_GlobalTheory_PlaceIsometry_ipO_translates
-- name    : GlobalTheory.PlaceIsometry.ipO_translates
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:49:58.441462+00:00
-- url     : https://prove2.me/theorems/6b0833da-51cf-57c3-8e5d-b368a7b7a97e
-- title:
--   Place Isometry: ip O translates
-- statement:
--   The Place Isometry construction uses the ip O translates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchrodingerModelIsometryHalfLatticeVolumeOne.lean#L75-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchrodingerModelIsometryHalfLatticeVolumeOne.lean#L75-L116

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_5f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSchwartzBruhatHalfIffPullbackMatrixStatement
import Definitions.hex_38.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatHalfSpanModulatedTranslatesStatement
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerModelIsometryHalfLatticeVolumeOne
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceIsometry
open GlobalTheory.SplitScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
open Classical

theorem GlobalTheory.PlaceIsometry.ipO_translates (hψ : IsStdChar D ψ (-1)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) {a : AE D}
    (ha : IsSplitIdem D a) {μ : Measure (WO S T)} {𝓕 : Set (WO S T)} (hμ : IsCovolOne (ratL T S) μ 𝓕)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (hl : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) f)
    (hn : nrm2 μ 𝓕 f = 1) {x x' y y' : WO S T} (hx : IsHalf a x) (hx' : IsHalf a x') (hy : IsHalf (cA D a) y)
    (hy' : IsHalf (cA D a) y') :
    ipO μ 𝓕 (heisO ψ S T y (heisO ψ S T x f)) (heisO ψ S T y' (heisO ψ S T x' f)) =
      if x - x' ∈ (latO S T ΛS ΛT fun _ => True) ∧ y - y' ∈ latO S T ΛS ΛT fun _ => True then
        ψ (symplO S T (y - y') x') else 0 := by sorry
