-- Prove2me | Theorems.hex_49.hex_7a.Thm_GlobalTheory_JSW_KirFin_Eqv_apply_mir
-- name    : GlobalTheory.JSW.KirFin.Eqv.apply_mir
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:52:04.534918+00:00
-- url     : https://prove2.me/theorems/497a9842-7eb9-5d50-b7e0-917f0ecb204b
-- title:
--   Eqv: apply mir
-- statement:
--   The Eqv construction uses the apply mir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L315-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L315-L318

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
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
variable {F : Type} [NormedField F]
variable {m : ℕ}

theorem GlobalTheory.JSW.KirFin.Eqv.apply_mir {ψ : AddChar F ℂ} {W : GL (Fin (m + 2)) F → ℂ} (h : Eqv ψ W) (g : GL (Fin (m + 1)) F)
    (x : Fin (m + 1) → F) : W (mir g x) = ψ (x (Fin.last m)) * W (cor g) := by sorry
