-- Prove2me | Theorems.hex_b7.hex_00.Thm_GlobalTheory_CompanionTheory_MM_RealId_det_id
-- name    : GlobalTheory.CompanionTheory.MM.RealId.det_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T07:00:15.345311+00:00
-- url     : https://prove2.me/theorems/b7004c14-d422-5a5a-9be5-70ef92f184de
-- title:
--   Real Id: det id
-- statement:
--   The Real Id construction uses the det id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanHeightDeterminantFormula.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanHeightDeterminantFormula.lean#L33-L45

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_26.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanHeightDeterminantFormula
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM GlobalTheory.CompanionTheory.MM.RealId

theorem GlobalTheory.CompanionTheory.MM.RealId.det_id {n : ℕ} (A B C Dm : Matrix (Fin n) (Fin n) ℂ) (hu : A * Aᴴ + B * Bᴴ = 1)
    (hA : Dm * A = -1) (hB : Dm * B = -C) (hC : Cᴴ = C) :
    (1 + C * C).det.re = ‖Dm.det‖ ^ 2 := by sorry
