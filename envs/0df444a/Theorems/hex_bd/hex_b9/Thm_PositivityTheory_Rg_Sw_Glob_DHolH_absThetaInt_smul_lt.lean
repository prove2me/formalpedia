-- Prove2me | Theorems.hex_bd.hex_b9.Thm_PositivityTheory_Rg_Sw_Glob_DHolH_absThetaInt_smul_lt
-- name    : PositivityTheory.Rg.Sw.Glob.DHolH.absThetaInt_smul_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:10:56.362956+00:00
-- url     : https://prove2.me/theorems/bdb9458b-d878-5866-80dd-c11772adb2c7
-- title:
--   DHol H: abs Theta Int smul lt
-- statement:
--   The DHol H construction uses the abs Theta Int smul lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/IntegrableAbsThetaToReal.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/IntegrableAbsThetaToReal.lean#L40-L47

import Definitions.hex_d9.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DifferenceQuotientIsometryExchangeAlt
import Definitions.hex_f5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableStandardPairThetaWeilRange
import Definitions.hex_f7.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_IntegrableAbsThetaToReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ComplexConjugate TensorProduct ENNReal Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn GlobalTheory.SiegelFormula
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DHolH
variable {D : D7} {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DHolH.absThetaInt_smul_lt (V : HSp D) (ν : Measure (GA D V)) (c : ℂ) {M : Mx D V.rank n → ℂ}
    (hM : absThetaInt V ν M < ⊤) : absThetaInt V ν (c • M) < ⊤ := by sorry
