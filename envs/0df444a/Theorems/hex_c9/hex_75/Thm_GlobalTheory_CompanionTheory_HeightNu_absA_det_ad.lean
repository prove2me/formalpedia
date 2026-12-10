-- Prove2me | Theorems.hex_c9.hex_75.Thm_GlobalTheory_CompanionTheory_HeightNu_absA_det_ad
-- name    : GlobalTheory.CompanionTheory.HeightNu.absA_det_ad
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:07:22.981862+00:00
-- url     : https://prove2.me/theorems/c9759667-f164-5756-b077-c82f189611a4
-- title:
--   Height Nu: abs A det ad
-- statement:
--   The Height Nu construction uses the abs A det ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylUnipotentIwasawaHeight.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylUnipotentIwasawaHeight.lean#L26-L36

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_e1.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCompChar
import Definitions.hex_13.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylUnipotentIwasawaHeight
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeightNu
open GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect

theorem GlobalTheory.CompanionTheory.HeightNu.absA_det_ad {D : D7} {n : ℕ} (a : GL (Fin n) (AE D)) :
    absA D (Matrix.GeneralLinearGroup.det (ad a)) =
      (absA D (Matrix.GeneralLinearGroup.det a))⁻¹ := by sorry
