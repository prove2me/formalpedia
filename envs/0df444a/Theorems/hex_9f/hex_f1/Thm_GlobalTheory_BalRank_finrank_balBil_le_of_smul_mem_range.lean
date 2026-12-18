-- Prove2me | Theorems.hex_9f.hex_f1.Thm_GlobalTheory_BalRank_finrank_balBil_le_of_smul_mem_range
-- name    : GlobalTheory.BalRank.finrank_balBil_le_of_smul_mem_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:41:27.038778+00:00
-- url     : https://prove2.me/theorems/9ff16ae3-8c05-5323-9e96-e3dc807864a9
-- title:
--   Bal Rank: finrank bal Bil le of smul mem range
-- statement:
--   The Bal Rank construction uses the finrank bal Bil le of smul mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankBalancedIntBilinFormsEqOfFiniteIndex.lean#L9-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankBalancedIntBilinFormsEqOfFiniteIndex.lean#L9-L39

import Mathlib
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_5e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedIntBilinFormsEqOfFiniteIndex
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.BalRank

theorem GlobalTheory.BalRank.finrank_balBil_le_of_smul_mem_range {O : Type} [CommRing O] (bar : O → O) (X Y : Type)
    [AddCommGroup X] [Module O X] [Module.Free ℤ X] [Module.Finite ℤ X]
    [AddCommGroup Y] [Module O Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (f : Y →ₗ[O] X) (m : ℕ) (hm : 0 < m) (hf : ∀ x : X, m • x ∈ LinearMap.range f) :
    Module.finrank ℤ (balBil bar X) ≤ Module.finrank ℤ (balBil bar Y) := by sorry
