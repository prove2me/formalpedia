-- Prove2me | Theorems.hex_c6.hex_f1.Thm_PositivityTheory_Rg_Sw_Glob_gLsing_core
-- name    : PositivityTheory.Rg.Sw.Glob.gLsing_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:41:32.155092+00:00
-- url     : https://prove2.me/theorems/c6f10be9-8421-5c7c-9065-a5401072657f
-- title:
--   Glob: g Lsing core
-- statement:
--   The Glob construction uses the g Lsing core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LamSing.lean#L76-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LamSing.lean#L76-L344

import Definitions.hex_08.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_HermCocompact
import Definitions.hex_8b.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoissonSummationHermitianLattice
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Definitions.hex_3e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LamSing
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open GlobalTheory.CompanionTheory.HermPoisson
variable {D : D7} {n : ℕ}
open LamSingH
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

theorem PositivityTheory.Rg.Sw.Glob.gLsing_core (hFZ : FourierZeroN) (hTS : TwoSided) (hD : DenseTau) (hCD : PositivityTheory.PfSWUS.CoefDataExists)
    (hNb : NbFacts) (hCh : CharFacts) (hCo : HermCocompact) (hSp : SplitTauP) (hNt : NbTauP) (hPer : ChiPer) :
    GLsing := by sorry
