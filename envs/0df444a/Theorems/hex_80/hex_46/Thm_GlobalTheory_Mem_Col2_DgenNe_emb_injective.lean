-- Prove2me | Theorems.hex_80.hex_46.Thm_GlobalTheory_Mem_Col2_DgenNe_emb_injective
-- name    : GlobalTheory.Mem.Col2.DgenNe.emb_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:49:18.23952+00:00
-- url     : https://prove2.me/theorems/8046be41-4e50-5372-b4b3-a172544f9048
-- title:
--   Dgen Ne: emb injective
-- statement:
--   The Dgen Ne construction uses the emb injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntMemInverseHalfDifferent.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntMemInverseHalfDifferent.lean#L9-L13

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntMemInverseHalfDifferent
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective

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

theorem GlobalTheory.Mem.Col2.DgenNe.emb_injective {R : Ranks} (H : Host R) : Function.Injective H.emb := by sorry
