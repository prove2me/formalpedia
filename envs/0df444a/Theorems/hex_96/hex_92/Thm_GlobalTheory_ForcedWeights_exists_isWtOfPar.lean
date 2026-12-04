-- Prove2me | Theorems.hex_96.hex_92.Thm_GlobalTheory_ForcedWeights_exists_isWtOfPar
-- name    : GlobalTheory.ForcedWeights.exists_isWtOfPar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:04:35.17619+00:00
-- url     : https://prove2.me/theorems/96923ccc-3676-5e4c-a6aa-b61d998bd634
-- title:
--   Forced Weights: exists is Wt Of Par
-- statement:
--   The Forced Weights construction uses the exists is Wt Of Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HcParameterEAddHalfShiftLeBSucc.lean#L131-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HcParameterEAddHalfShiftLeBSucc.lean#L131-L164

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_9d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamGeoEqFormula
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ForcedWeights

theorem GlobalTheory.ForcedWeights.exists_isWtOfPar {ι : Type} [Fintype ι] (f : ι → ℚ) (hf : Function.Injective f)
    (hz : ∀ x, ∃ z : ℤ, f x = z) {N : ℕ} (hN : Fintype.card ι = N) (hodd : Odd N) :
    ∃ lam : DomWeight N, Bridge.IsWtOfPar lam (Finset.univ.image fun x => (f x, true)) := by sorry
