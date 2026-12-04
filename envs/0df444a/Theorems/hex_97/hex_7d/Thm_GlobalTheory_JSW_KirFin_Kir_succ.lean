-- Prove2me | Theorems.hex_97.hex_7d.Thm_GlobalTheory_JSW_KirFin_Kir_succ
-- name    : GlobalTheory.JSW.KirFin.Kir.succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:53:38.149684+00:00
-- url     : https://prove2.me/theorems/977d87f1-d139-5c79-8c90-6b6845b59242
-- title:
--   Kir: succ
-- statement:
--   The Kir construction uses the succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L381-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L381-L420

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

theorem GlobalTheory.JSW.KirFin.Kir.succ [ProperSpace F] [IsUltrametricDist F] {ψ : AddChar F ℂ} (hψ : IsLocallyConstant ψ) (hψ1 : ψ ≠ 1)
    (H : Kir ψ m) : Kir ψ (m + 1) := by sorry
