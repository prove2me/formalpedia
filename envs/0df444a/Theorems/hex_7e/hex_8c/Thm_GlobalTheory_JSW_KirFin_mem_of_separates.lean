-- Prove2me | Theorems.hex_7e.hex_8c.Thm_GlobalTheory_JSW_KirFin_mem_of_separates
-- name    : GlobalTheory.JSW.KirFin.mem_of_separates
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:52:04.249214+00:00
-- url     : https://prove2.me/theorems/7e8c014e-1c3e-574d-9e16-e3ea19dc2124
-- title:
--   Kir Fin: mem of separates
-- statement:
--   The Kir Fin construction uses the mem of separates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L13-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L13-L63

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KirFin

theorem GlobalTheory.JSW.KirFin.mem_of_separates {X : Type} [TopologicalSpace X] [CompactSpace X] (A : Subalgebra ℂ (X → ℂ))
    (hA : ∀ a ∈ A, IsLocallyConstant a) (hs : ∀ x y, x ≠ y → ∃ a ∈ A, a x ≠ a y) {f : X → ℂ}
    (hf : IsLocallyConstant f) : f ∈ A := by sorry
