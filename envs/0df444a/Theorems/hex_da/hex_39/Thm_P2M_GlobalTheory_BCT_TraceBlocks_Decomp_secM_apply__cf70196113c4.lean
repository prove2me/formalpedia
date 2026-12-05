-- Prove2me | Theorems.hex_da.hex_39.Thm_P2M_GlobalTheory_BCT_TraceBlocks_Decomp_secM_apply__cf70196113c4
-- name    : P2M_GlobalTheory_BCT_TraceBlocks_Decomp_secM_apply__cf70196113c4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:24:58.744539+00:00
-- url     : https://prove2.me/theorems/da39219b-6395-51cb-939b-5a164c58a776
-- title:
--   P2 M Global Theory BCT Trace Blocks Decomp sec M apply  cf70196113c4: P2 M Global Theory BCT Trace Blocks Decomp sec M apply  cf70196113c4
-- statement:
--   The P2 M Global Theory BCT Trace Blocks Decomp sec M apply  cf70196113c4 construction uses the P2 M Global Theory BCT Trace Blocks Decomp sec M apply  cf70196113c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantFunctionEqFinsumDoubleCosetSections.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantFunctionEqFinsumDoubleCosetSections.lean#L11-L13

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Definitions.hex_98.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantFunctionEqFinsumDoubleCosetSections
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
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks GlobalTheory.BCT.TraceBlocks.Decomp
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

theorem P2M_GlobalTheory_BCT_TraceBlocks_Decomp_secM_apply__cf70196113c4 (ι : H →* G) (ρ : Representation ℂ H V) (K : Subgroup G) (x : G) (v : V) (y : G) :
    secM ι ρ K x v y =
      ((stabCard ι K x : ℂ))⁻¹ • (∑ᶠ h : H, if (ι h * x)⁻¹ * y ∈ K then ρ h else 0) v := by sorry

alias «GlobalTheory».«BCT».«TraceBlocks».«Decomp».«secM_apply'» := P2M_GlobalTheory_BCT_TraceBlocks_Decomp_secM_apply__cf70196113c4
