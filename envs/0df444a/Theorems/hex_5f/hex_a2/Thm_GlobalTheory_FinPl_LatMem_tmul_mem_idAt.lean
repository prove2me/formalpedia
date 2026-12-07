-- Prove2me | Theorems.hex_5f.hex_a2.Thm_GlobalTheory_FinPl_LatMem_tmul_mem_idAt
-- name    : GlobalTheory.FinPl.LatMem.tmul_mem_idAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T20:59:38.178676+00:00
-- url     : https://prove2.me/theorems/5fa20a15-e002-571a-a8df-d5c2cf203ab5
-- title:
--   Lat Mem: tmul mem id At
-- statement:
--   The Lat Mem construction uses the tmul mem id At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemHomLatticeCompletionIffSupportedMaps.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemHomLatticeCompletionIffSupportedMaps.lean#L76-L82

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl Matrix
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LatMem
variable {D : D7}

theorem GlobalTheory.FinPl.LatMem.tmul_mem_idAt {P : Pl D → Prop} {α : Af D.host.F} (hα : ∀ v, ¬ P v → evalV D.host.F v α = 0) (e : D.host.E) :
    pairA D.host.F 0 α ⊗ₜ[D.host.F] e ∈ idAt D P := by sorry
