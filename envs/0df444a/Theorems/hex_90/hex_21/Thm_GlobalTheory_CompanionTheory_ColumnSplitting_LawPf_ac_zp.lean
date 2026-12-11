-- Prove2me | Theorems.hex_90.hex_21.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_LawPf_ac_zp
-- name    : GlobalTheory.CompanionTheory.ColumnSplitting.LawPf.ac_zp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:57:45.227481+00:00
-- url     : https://prove2.me/theorems/90215974-4d99-5e47-8421-5f301ea15326
-- title:
--   Law Pf: ac zp
-- statement:
--   The Law Pf construction uses the ac zp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LawOfOrbitMeasure.lean#L56-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LawOfOrbitMeasure.lean#L56-L80

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_a2.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerImageNoDualComponent
import Definitions.hex_99.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MeanPairingLieDerivativeAntisymm
import Definitions.hex_80.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntertwiningStabilizerTranslateScalar
import Definitions.hex_dc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddHaarCharLeftRightMatrixMulAdeleTensor
import Definitions.hex_11.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LawOfOrbitMeasure
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting GlobalTheory.CompanionTheory.ColumnSplitting.LawPf
variable {D : D7} {n t : ℕ} {B W : HSp D}

theorem GlobalTheory.CompanionTheory.ColumnSplitting.LawPf.ac_zp (d : HypDec B W t) (hn : W.rank + t = n) (x₀ : Matrix (Fin W.rank) (Fin W.rank) D.host.E)
    {g : GA D B} {α : Mx D t t} {c : Mx D t W.rank} {b : GA D W}
    (h1 : mm (mt B g) d.jX = mm d.jX α) (h2 : mm (mt B g) d.j0 = mm d.jX c + mm d.j0 (mt W b)) (p : Par D n t W) :
    ac B g (zp d hn x₀ p) =
      zp d hn x₀ (p.1 * b⁻¹, mm α p.2.1 + jn hn (mm c (ww W x₀ p.1)) 0, p.2.2) := by sorry
