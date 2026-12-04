-- Prove2me | Theorems.hex_b2.hex_a1.Thm_P2M_GlobalTheory_JSW_KirFin_superDiag_one__f297e01f1b27
-- name    : P2M_GlobalTheory_JSW_KirFin_superDiag_one__f297e01f1b27
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:36:00.687157+00:00
-- url     : https://prove2.me/theorems/b2a1374d-8864-5175-82c6-3c2a3a199cf2
-- title:
--   P2 M Global Theory JSW Kir Fin super Diag one  f297e01f1b27: P2 M Global Theory JSW Kir Fin super Diag one  f297e01f1b27
-- statement:
--   The P2 M Global Theory JSW Kir Fin super Diag one  f297e01f1b27 construction uses the P2 M Global Theory JSW Kir Fin super Diag one  f297e01f1b27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L279-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L279-L282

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

theorem P2M_GlobalTheory_JSW_KirFin_superDiag_one__f297e01f1b27 : superDiag (1 : GL (Fin m) F) = 0 := by sorry

alias «GlobalTheory».«JSW».«KirFin».«superDiag_one'» := P2M_GlobalTheory_JSW_KirFin_superDiag_one__f297e01f1b27
