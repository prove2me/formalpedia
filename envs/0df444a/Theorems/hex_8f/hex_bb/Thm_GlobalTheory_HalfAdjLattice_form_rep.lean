-- Prove2me | Theorems.hex_8f.hex_bb.Thm_GlobalTheory_HalfAdjLattice_form_rep
-- name    : GlobalTheory.HalfAdjLattice.form_rep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:56:52.686466+00:00
-- url     : https://prove2.me/theorems/8fbbad6a-c014-5c30-9d3a-2e316aca159f
-- title:
--   Half Adj Lattice: form rep
-- statement:
--   The Half Adj Lattice construction uses the form rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentSumSelfDualFramesBound.lean#L140-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentSumSelfDualFramesBound.lean#L140-L146

import Mathlib
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumSelfDualFramesBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.HalfAdjLattice
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas.Lat
variable {D : D7}

theorem GlobalTheory.HalfAdjLattice.form_rep (S : HSp D) (w v : Fin S.rank → D.host.E) :
    (fun a => star (star ((w ᵥ* S.gram⁻¹) a))) ⬝ᵥ (S.gram *ᵥ v) = w ⬝ᵥ v := by sorry
