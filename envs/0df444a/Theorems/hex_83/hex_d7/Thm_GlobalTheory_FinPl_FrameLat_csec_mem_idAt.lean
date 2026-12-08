-- Prove2me | Theorems.hex_83.hex_d7.Thm_GlobalTheory_FinPl_FrameLat_csec_mem_idAt
-- name    : GlobalTheory.FinPl.FrameLat.csec_mem_idAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:36:11.693698+00:00
-- url     : https://prove2.me/theorems/83d7d26f-22a5-5abd-8b81-2fa4cc0a76c3
-- title:
--   Frame Lat: csec mem id At
-- statement:
--   The Frame Lat construction uses the csec mem id At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualSplitComponentIsLatticeStabilizerEq.lean#L232-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualSplitComponentIsLatticeStabilizerEq.lean#L232-L235

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_01.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAll
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdempotentActsOnSupportedAndOff
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel ValuativeRel Matrix NumberField
open scoped Pointwise TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.FrameLat
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k)
variable {p} {S : HSp D} {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.FinPl.FrameLat.csec_mem_idAt (c : k) : cA D (p.sec c) ∈ idAt D (· = p.v) := by sorry
