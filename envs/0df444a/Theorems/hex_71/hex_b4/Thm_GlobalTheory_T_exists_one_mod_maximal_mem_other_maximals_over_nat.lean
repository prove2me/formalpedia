-- Prove2me | Theorems.hex_71.hex_b4.Thm_GlobalTheory_T_exists_one_mod_maximal_mem_other_maximals_over_nat
-- name    : GlobalTheory.T.exists_one_mod_maximal_mem_other_maximals_over_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:33:08.343487+00:00
-- url     : https://prove2.me/theorems/71b4e11d-26ad-556c-bb55-455da4a3d4a8
-- title:
--   T: exists one mod maximal mem other maximals over nat
-- statement:
--   The T construction uses the exists one mod maximal mem other maximals over nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOneModMaximalMemOtherMaximalsOverNatStatement.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOneModMaximalMemOtherMaximalsOverNatStatement.lean#L11-L13

import Mathlib
import Definitions.hex_d6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneModMaximalMemOtherMaximalsOverNat
import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_95.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneModMaximalMemOtherMaximalsOverNatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_one_mod_maximal_mem_other_maximals_over_nat : ∀ {E : Type} [Field E] [NumberField E] (n : ℕ) (hn : 0 < n) (𝔭 : Ideal (𝓞 E)) (h𝔭 : 𝔭.IsMaximal),
    ∃ e : 𝓞 E, e - 1 ∈ 𝔭 ∧ ∀ 𝔮 : Ideal (𝓞 E), 𝔮.IsMaximal → (n : 𝓞 E) ∈ 𝔮 → 𝔮 ≠ 𝔭 → e ∈ 𝔮 := by sorry
