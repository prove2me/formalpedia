-- Prove2me | Theorems.hex_ce.hex_db.Thm_GlobalTheory_LowFilt_CoisBar_mem_nsmul_of_dvd
-- name    : GlobalTheory.LowFilt.CoisBar.mem_nsmul_of_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:44:26.916725+00:00
-- url     : https://prove2.me/theorems/cedb71dc-ebd9-5f97-8390-5bf359a0be02
-- title:
--   Cois Bar: mem nsmul of dvd
-- statement:
--   The Cois Bar construction uses the mem nsmul of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicImageNotOntoModConjIdeal.lean#L62-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicImageNotOntoModConjIdeal.lean#L62-L74

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_aa.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveModOfSurjectiveModOpposite
import Definitions.hex_41.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModuliOfSignatureEq
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicImageNotOntoModConjIdeal
import Theorems.hex_d0.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_H1_mem_nsmul_of_dvd
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.LowFilt GlobalTheory.LowFilt.CoisBar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {Z Z' : Submodule (𝓞 E) D.La}

theorem GlobalTheory.LowFilt.CoisBar.mem_nsmul_of_dvd (h : IsOpp D Z Z') {p : ℕ} (hp : 0 < p) {z : D.La} (hz : z ∈ Z)
    (hd : ∀ b ∈ Z', (p : ℤ) ∣ D.EF z b) : ∃ w ∈ Z, z = p • w := by sorry
