-- Prove2me | Theorems.hex_72.hex_c0.Thm_GlobalTheory_LeviHC_CapAlg_exists_poly
-- name    : GlobalTheory.LeviHC.CapAlg.exists_poly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:45:49.447584+00:00
-- url     : https://prove2.me/theorems/72c06871-c4ea-5244-8be7-48f6e78c2ad5
-- title:
--   Cap Alg: exists poly
-- statement:
--   The Cap Alg construction uses the exists poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraCapelliUniformDiagonalBlocks.lean#L89-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraCapelliUniformDiagonalBlocks.lean#L89-L105

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_60.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingMonicOperatorPolynomials
import Definitions.hex_04.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyMapOfSum
import Definitions.hex_9a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanAdjoinStatement
import Definitions.hex_b1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraCapelliUniformDiagonalBlocks
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_07.hex_6f.Thm_GlobalTheory_LeviHC_MidBlock_comm_qdet
import Theorems.hex_4e.hex_12.Thm_GlobalTheory_LeviHC_MidBlock_mem_stab
import Theorems.hex_5a.hex_de.Thm_GlobalTheory_LeviHC_MidBlock_qdet_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.CapAlg
open GlobalTheory.LeviHC.MidBlock (stab mem_stab comm_qdet qdet_map)

theorem GlobalTheory.LeviHC.CapAlg.exists_poly {V : Type} [AddCommGroup V] [Module ℂ V] (K : Submodule ℂ V) (A : Subalgebra ℂ (Module.End ℂ V))
    {T : Module.End ℂ V} (hT : T ∈ A) (w : V) (hf : FinMod K A w) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ Polynomial.aeval T p w ∈ K := by sorry
