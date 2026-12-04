-- Prove2me | Theorems.hex_c7.hex_c7.Thm_GlobalTheory_ConjHalfOnto_rk_mem_lat
-- name    : GlobalTheory.ConjHalfOnto.rk_mem_lat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:14:02.42701+00:00
-- url     : https://prove2.me/theorems/c7c73553-54f6-5b46-af52-8189ec17d1b2
-- title:
--   Conj Half Onto: rk mem lat
-- statement:
--   The Conj Half Onto construction uses the rk mem lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugatePlaceBoundedMatrixFromConjugateHalfHomL.lean#L51-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugatePlaceBoundedMatrixFromConjugateHalfHomL.lean#L51-L76

import Mathlib
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_a7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemCompletedLatticeIffDualSplitPlace
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_61.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceColumnMemCompletedLatticeIffFrameIntegStatement
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjPartMemCompletedSelfDualLatticeIffSplitPlaceStatement
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_c4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatePlaceBoundedMatrixFromConjugateHalfHomL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConjHalfOnto
open GlobalTheory.SplitHecke GlobalTheory.SplitHomLattice Formalism.L2.NTheta GlobalTheory.LatticeStable GlobalTheory.SplitScalar
variable {D : D7}

theorem GlobalTheory.ConjHalfOnto.rk_mem_lat (S T : HSp D) (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E))
    {a : D.host.E} (ha : a ∈ D.host.AA)
    {s : Fin S.rank → Af D.host.F ⊗[D.host.F] D.host.E} (hs : s ∈ latHat D.host.F D.host.E ΛS)
    {t : Fin T.rank → Af D.host.F ⊗[D.host.F] D.host.E} (ht : t ∈ latHat D.host.F D.host.E ΛT) :
    rk S T a s t ∈ latO S T ΛS ΛT fun _ => True := by sorry
