-- Prove2me | Theorems.hex_bf.hex_d2.Thm_GlobalTheory_CenFrame_nat_mem_of_overPl
-- name    : GlobalTheory.CenFrame.nat_mem_of_overPl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T10:26:29.789724+00:00
-- url     : https://prove2.me/theorems/bfd2a8dd-3c2e-570d-b482-6b6466dad870
-- title:
--   Cen Frame: nat mem of over Pl
-- statement:
--   The Cen Frame construction uses the nat mem of over Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SeriesLocalOfHypothesis.lean#L181-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SeriesLocalOfHypothesis.lean#L181-L186

import Mathlib
import Definitions.hex_bd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompOfOne
import Definitions.hex_ed.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftFormLvlOp
import Definitions.hex_7b.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFrameUnitaryDivisorSplit
import Definitions.hex_e1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivOutsideListProd
import Definitions.hex_7d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitReductionStandardFrameConj
import Definitions.hex_67.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetOneAddVecMulVecSingle
import Definitions.hex_a8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOrIsConjPlaceOfOverSplitPlace
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_fa.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitPlaceWPlGw
import Definitions.hex_c9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlacesUnder
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeCongruenceInLevelCharacterOne
import Definitions.hex_35.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsXdAllIff
import Definitions.hex_3e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyConjunctionMono
import Definitions.hex_50.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PinOfNTrue
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebSplitNd
import Definitions.hex_96.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CentralOfTameCoupled
import Definitions.hex_b7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProvisionalRowsFurtherCompatibilitiesAtState
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeriesLocalOfHypothesis
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.RecTie GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.HeightCounting
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CenFrame
variable {D : D7}

theorem GlobalTheory.CenFrame.nat_mem_of_overPl {P P' : Formalism.L2.DIV.Pl D.host.E} {v} (h : NG.OverPl P v) (h' : NG.OverPl P' v) {p : ℕ}
    (hp : (p : 𝓞 D.host.E) ∈ P.asIdeal) : (p : 𝓞 D.host.E) ∈ P'.asIdeal := by sorry
