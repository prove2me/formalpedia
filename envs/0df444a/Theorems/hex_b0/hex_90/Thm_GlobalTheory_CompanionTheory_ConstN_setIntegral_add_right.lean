-- Prove2me | Theorems.hex_b0.hex_90.Thm_GlobalTheory_CompanionTheory_ConstN_setIntegral_add_right
-- name    : GlobalTheory.CompanionTheory.ConstN.setIntegral_add_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:09:17.465854+00:00
-- url     : https://prove2.me/theorems/b090a797-de0e-51d8-a2c8-8e125e913e50
-- title:
--   Const N: set Integral add right
-- statement:
--   The Const N construction uses the set Integral add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvarianceOfConstantFourierCoefficient.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvarianceOfConstantFourierCoefficient.lean#L17-L29

import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_00.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvarianceOfConstantFourierCoefficient
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_18.hex_40.Thm_GlobalTheory_FJZero_setIntegral_add_right
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_HeisOrtho_setIntegral_add_right
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConstN
open GlobalTheory.CompanionTheory.FourierN
open Pointwise

theorem GlobalTheory.CompanionTheory.ConstN.setIntegral_add_right {A : Type*} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd A] (L : AddSubgroup A)
    [Countable L] (lam : Measure A) [lam.IsAddLeftInvariant] {𝓖 : Set A} (hFD : IsAddFundamentalDomain L 𝓖 lam)
    (φ : A → ℂ) (hper : ∀ γ ∈ L, ∀ x, φ (γ + x) = φ x) (b : A) :
    ∫ x in 𝓖, φ (x + b) ∂lam = ∫ x in 𝓖, φ x ∂lam := by sorry
