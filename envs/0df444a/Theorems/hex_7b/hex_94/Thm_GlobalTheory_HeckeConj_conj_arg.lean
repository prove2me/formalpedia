-- Prove2me | Theorems.hex_7b.hex_94.Thm_GlobalTheory_HeckeConj_conj_arg
-- name    : GlobalTheory.HeckeConj.conj_arg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:19:52.175201+00:00
-- url     : https://prove2.me/theorems/7b94f86a-3e5d-525a-89ba-edcea3d31246
-- title:
--   Hecke Conj: conj arg
-- statement:
--   The Hecke Conj construction uses the conj arg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousAlg.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousAlg.lean#L25-L29

import Mathlib
import Definitions.hex_ca.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFrames
import Definitions.hex_7a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LocWeil
open Formalism.MainNotions.KudlaSiegelWeil (Pl FinF FinE FF Over Split LocW Restr IntV)
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (ConjIsom basConj omTens toHom)
open Formalism.IndefR.Datum (IsHalf IsLatVac)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeConj

theorem GlobalTheory.HeckeConj.conj_arg (z : ℂ) (hz : z ≠ 0) :
    starRingEnd ℂ z / (‖starRingEnd ℂ z‖ : ℂ) = (z / (‖z‖ : ℂ))⁻¹ := by sorry
