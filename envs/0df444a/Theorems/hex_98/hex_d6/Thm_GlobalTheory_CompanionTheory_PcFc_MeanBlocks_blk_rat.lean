-- Prove2me | Theorems.hex_98.hex_d6.Thm_GlobalTheory_CompanionTheory_PcFc_MeanBlocks_blk_rat
-- name    : GlobalTheory.CompanionTheory.PcFc.MeanBlocks.blk_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:04:15.692705+00:00
-- url     : https://prove2.me/theorems/98d67098-a773-5607-9f24-e3284ededc3e
-- title:
--   Mean Blocks: blk rat
-- statement:
--   The Mean Blocks construction uses the blk rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/BoxIntegrals/MeanBlocks.lean#L87-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/BoxIntegrals/MeanBlocks.lean#L87-L112

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
import Definitions.hex_b8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorOneVariablePreservesSqNormOrthogonal
import Definitions.hex_7d.hex_d4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_BoxIntegrals_MeanBlocks
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_e7.hex_c1.Thm_GlobalTheory_Eis_Conv_blk_rat
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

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

theorem GlobalTheory.CompanionTheory.PcFc.MeanBlocks.blk_rat (hn : ρ + p = n) (u : hermA D p × (Mx D ρ p × hermA D ρ)) :
    blk hn u ∈ ratHerm D n ↔ u ∈ (ratHerm D p).prod ((ratMx D ρ p).prod (ratHerm D ρ)) := by sorry
