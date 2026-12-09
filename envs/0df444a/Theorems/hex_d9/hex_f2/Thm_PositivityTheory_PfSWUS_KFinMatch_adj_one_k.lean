-- Prove2me | Theorems.hex_d9.hex_f2.Thm_PositivityTheory_PfSWUS_KFinMatch_adj_one_k
-- name    : PositivityTheory.PfSWUS.KFinMatch.adj_one_k
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:23:21.019372+00:00
-- url     : https://prove2.me/theorems/d9f27c33-3f98-5b55-b0a4-0d75b8dd2ff7
-- title:
--   KFin Match: adj one k
-- statement:
--   The KFin Match construction uses the adj one k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/FiniteMatchingK2/FinitePlacesMatch.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/FiniteMatchingK2/FinitePlacesMatch.lean#L14-L16

import Definitions.hex_98.hex_d3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_FinMatchGen
import Definitions.hex_fa.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FiniteMatchingK2_FinitePlacesMatch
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
open NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.KFinMatch

theorem PositivityTheory.PfSWUS.KFinMatch.adj_one_k {D : D7} {n : ℕ} : adj (1 : Mx D n n) = 1 := by sorry
