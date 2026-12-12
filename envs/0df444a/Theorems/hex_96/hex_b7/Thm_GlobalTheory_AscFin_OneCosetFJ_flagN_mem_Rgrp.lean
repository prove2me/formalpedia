-- Prove2me | Theorems.hex_96.hex_b7.Thm_GlobalTheory_AscFin_OneCosetFJ_flagN_mem_Rgrp
-- name    : GlobalTheory.AscFin.OneCosetFJ.flagN_mem_Rgrp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:49:30.195583+00:00
-- url     : https://prove2.me/theorems/96b7b53c-e0bb-59c9-ab19-a2845e2da004
-- title:
--   One Coset FJ: flag N mem Rgrp
-- statement:
--   The One Coset FJ construction uses the flag N mem Rgrp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiLevelOneCosetAtGoodPlace.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiLevelOneCosetAtGoodPlace.lean#L26-L35

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_e6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatMapSupportProof
import Definitions.hex_ad.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionSelfDualWittSplitAtPlace
import Definitions.hex_09.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupActionFourierBesselBasePoint
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAll
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrbitAny
import Definitions.hex_c8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiLevelOneCosetAtGoodPlace
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.OneCosetFJ
open GlobalTheory.FinPl (Pl colMul)
open GlobalTheory.FinPl.SuppShift
variable {D : D7}

theorem GlobalTheory.AscFin.OneCosetFJ.flagN_mem_Rgrp {W W₀ : HSp D} {σ : ℕ} (d : HypDec W W₀ σ) (z : Fin W₀.rank → D.host.E) {n : GA D W}
    (hn : n ∈ flagN d) : n ∈ Rgrp W (xLast d z) := by sorry
