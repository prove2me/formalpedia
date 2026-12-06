-- Prove2me | Theorems.hex_bb.hex_0c.Thm_GlobalTheory_BCT_TraceBlocks_secM_mem_eqvM
-- name    : GlobalTheory.BCT.TraceBlocks.secM_mem_eqvM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:24:15.262759+00:00
-- url     : https://prove2.me/theorems/bb0cf376-3a74-55fe-a1ee-be42e2e2c135
-- title:
--   Trace Blocks: sec M mem eqv M
-- statement:
--   The Trace Blocks construction uses the sec M mem eqv M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantDoubleCosetSectionMemEquivariant.lean#L21-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantDoubleCosetSectionMemEquivariant.lean#L21-L51

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Definitions.hex_21.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantDoubleCosetSectionMemEquivariant
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks

theorem GlobalTheory.BCT.TraceBlocks.secM_mem_eqvM : ∀ (G H V : Type) [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    (ι : H →* G) (ρ : Representation ℂ H V) (K' : Subgroup G) (x : G) (v : V),
    secM ι ρ K' x v ∈ eqvM ι ρ K' := by sorry
