-- Prove2me | Theorems.hex_a9.hex_4f.Thm_UpperTheory_Lit_Cusp_decays_of_decayAt
-- name    : UpperTheory.Lit.Cusp.decays_of_decayAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:24:16.905684+00:00
-- url     : https://prove2.me/theorems/a94f3fcb-c341-52f8-b948-396995a42803
-- title:
--   Cusp: decays of decay At
-- statement:
--   The Cusp construction uses the decays of decay At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/FibreIntegralEqZero.lean#L17-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/FibreIntegralEqZero.lean#L17-L56

import Definitions.hex_2e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsClosedParabolicSubgroups
import Definitions.hex_c6.hex_7f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IntegralCoefEqZero
import Definitions.hex_c5.hex_f5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsCompactBall
import Definitions.hex_02.hex_e7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_FibreIntegralEqZero
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Cusp
open GlobalTheory.FibreAtTau

theorem UpperTheory.Lit.Cusp.decays_of_decayAt {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau) (v a : M.H τ)
    (h : DecayAt M τ v a (2 * V.rank ^ 2 + 1)) : Decays (Formalism.MainNotions.S.coefOn (ε := M.ε τ) (M.σ τ) a v) := by sorry
