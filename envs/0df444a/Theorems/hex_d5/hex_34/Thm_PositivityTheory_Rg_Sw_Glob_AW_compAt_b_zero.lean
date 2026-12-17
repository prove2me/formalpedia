-- Prove2me | Theorems.hex_d5.hex_34.Thm_PositivityTheory_Rg_Sw_Glob_AW_compAt_b_zero
-- name    : PositivityTheory.Rg.Sw.Glob.AW.compAt_b_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:37:29.101852+00:00
-- url     : https://prove2.me/theorems/d5340458-3e05-5f4d-b02a-e1b08f480a6c
-- title:
--   AW: comp At b zero
-- statement:
--   The AW construction uses the comp At b zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/CompAtMulOfOne.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/CompAtMulOfOne.lean#L43-L48

import Definitions.hex_25.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocalL2IsometryAlt
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Definitions.hex_1d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayAA
import Definitions.hex_5a.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayAC
import Definitions.hex_ed.hex_89.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_CompAtMulOfOne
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 100000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.AW
variable {D : D7} {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.AW.compAt_b_zero {θ : InfFam D} {τ : D.what₂.Tau} {x : G D n} {b : Mx D n n} (hx : IsTrivAt θ τ x)
    (h : mat x = blk4 1 b 0 1) : compAt θ τ b = 0 := by sorry
