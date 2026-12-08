-- Prove2me | Theorems.hex_bc.hex_3b.Thm_GlobalTheory_CompanionTheory_PcFc_MeanBlocks_mem_rat_iff
-- name    : GlobalTheory.CompanionTheory.PcFc.MeanBlocks.mem_rat_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:00:46.830781+00:00
-- url     : https://prove2.me/theorems/bc3bfee6-71de-56c8-9e6a-a42096d24afc
-- title:
--   Mean Blocks: mem rat iff
-- statement:
--   The Mean Blocks construction uses the mem rat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/BoxIntegrals/MeanBlocks.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/BoxIntegrals/MeanBlocks.lean#L79-L85

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
import Definitions.hex_b8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorOneVariablePreservesSqNormOrthogonal
import Definitions.hex_7d.hex_d4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_BoxIntegrals_MeanBlocks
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.PcFc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcFc GlobalTheory.CompanionTheory.PcFc.MeanBlocks
variable {D : D7} {n ρ p : ℕ}

theorem GlobalTheory.CompanionTheory.PcFc.MeanBlocks.mem_rat_iff {a b : ℕ} (x : Mx D a b) : x ∈ ratMx D a b ↔ ∀ i j, ∃ c, incA D c = x i j := by sorry
