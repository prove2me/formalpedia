-- Prove2me | Theorems.hex_9f.hex_5d.Thm_GlobalTheory_Mem_Col2_DgenNe_embT_injective
-- name    : GlobalTheory.Mem.Col2.DgenNe.embT_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:49:00.598848+00:00
-- url     : https://prove2.me/theorems/9f5d27c0-d50e-5bfb-bf03-7870a3d9bedd
-- title:
--   Dgen Ne: emb T injective
-- statement:
--   The Dgen Ne construction uses the emb T injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntMemInverseHalfDifferent.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntMemInverseHalfDifferent.lean#L15-L16

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntMemInverseHalfDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DgenNe

theorem GlobalTheory.Mem.Col2.DgenNe.embT_injective {R : Ranks} (H : Host R) : Function.Injective (embT H) := by sorry
