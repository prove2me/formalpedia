-- Prove2me | Theorems.hex_4f.hex_e9.Thm_GlobalTheory_JSW_KirFin_eventually_mem_orbit
-- name    : GlobalTheory.JSW.KirFin.eventually_mem_orbit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:53:51.097992+00:00
-- url     : https://prove2.me/theorems/4fe964c6-2874-50bd-80fc-c2462be8dcd2
-- title:
--   Kir Fin: eventually mem orbit
-- statement:
--   The Kir Fin construction uses the eventually mem orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L156-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L156-L175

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

theorem GlobalTheory.JSW.KirFin.eventually_mem_orbit (g : GL (Fin (m + 1)) F) (U : Set (GL (Fin (m + 1)) F)) (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∀ᶠ y in 𝓝 (lr g), ∀ h, lr h = y → ∃ p, lr p = lr 1 ∧ ∃ u ∈ U, h = p * g * u := by sorry
