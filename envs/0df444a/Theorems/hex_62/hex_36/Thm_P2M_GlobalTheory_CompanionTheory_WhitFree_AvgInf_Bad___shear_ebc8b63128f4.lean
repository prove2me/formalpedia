-- Prove2me | Theorems.hex_62.hex_36.Thm_P2M_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad___shear_ebc8b63128f4
-- name    : P2M_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad___shear_ebc8b63128f4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:04:15.269746+00:00
-- url     : https://prove2.me/theorems/6236acc8-1892-535e-ac7c-7a7fcd33fc6d
-- title:
--   P2 M Global Theory Companion Theory Whit Free Avg Inf Bad   shear ebc8b63128f4: P2 M Global Theory Companion Theory Whit Free Avg Inf Bad   shear ebc8b63128f4
-- statement:
--   The P2 M Global Theory Companion Theory Whit Free Avg Inf Bad   shear ebc8b63128f4 construction uses the P2 M Global Theory Companion Theory Whit Free Avg Inf Bad   shear ebc8b63128f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L147-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L147-L154

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_a8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
variable {K W : Type} [CommRing K] [Fintype W] [DecidableEq W] {n M : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad___shear_ebc8b63128f4 (κ : K ≃+* (W → ℂ)) (w v : W) (a : Fin n) (t : Fin n → ℂ)
    (X : Fin n → Fin M → K) (i : Fin M) :
    κ (shearK a (sig κ w a t) X a i) v = κ (X a i) v +
      ∑ b, (if b = a then 0 else if v = w then t b else 0) * κ (X b i) v := by sorry

alias «GlobalTheory».«CompanionTheory».«WhitFree».«AvgInf».«Bad».«κ_shear» := P2M_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad___shear_ebc8b63128f4
