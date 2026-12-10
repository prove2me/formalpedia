-- Prove2me | Theorems.hex_c4.hex_08.Thm_GlobalTheory_FlatLawsDuality_flatAt_dual
-- name    : GlobalTheory.FlatLawsDuality.flatAt_dual
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:47:17.678369+00:00
-- url     : https://prove2.me/theorems/c40814cb-1e45-5b8d-8401-89b771fa4ffd
-- title:
--   Flat Laws Duality: flat At dual
-- statement:
--   The Flat Laws Duality construction uses the flat At dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlatMapsSatisfyFlatLawsFinitePlaces.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlatMapsSatisfyFlatLawsFinitePlaces.lean#L46-L59

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_72.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsPreserveThetaFunctionsStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModelStatement
import Definitions.hex_c9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctionsStatement
import Definitions.hex_15.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatSchwartzEquivariantStatement
import Definitions.hex_66.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatIntertwinesWeilActionStatement
import Definitions.hex_d0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatSchwartzTargetUnipotentConjBesselCharacterStatement
import Definitions.hex_da.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumDescendsToWittCoreStatement
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsSatisfyFlatLawsFinitePlaces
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatLawsDuality
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {V V₀ W W₀ : HSp D} {ρ σ : ℕ} (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ σ)
  (vS : VolM D W.rank ρ) (vT : VolM D σ V₀.rank) (νU : Measure (UX D ρ)) (x : Mx D W.rank ρ) (y : Mx D V₀.rank σ)

theorem GlobalTheory.FlatLawsDuality.flatAt_dual (hψ : IsStdChar D ψ (-1)) (f : WO V W → ℂ) (hf : IsThetaFunO ψ V W f) (a : Mx D W.rank ρ)
    (ha : GlobalTheory.FinPl.UInv W x a) :
    flatAt ψ dV dW vS.μ vS.𝓕 vT.μ vT.𝓕 νU x y (heisO ψ V W (dV.extY W a) f) =
      ψ (symplO V W (dV.extX W x) (dV.extY W a)) • flatAt ψ dV dW vS.μ vS.𝓕 vT.μ vT.𝓕 νU x y f := by sorry
