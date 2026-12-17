-- Prove2me | Theorems.hex_57.hex_be.Thm_GlobalTheory_FlagZ_Univ_Uniq_sum_mem_low
-- name    : GlobalTheory.FlagZ.Univ.Uniq.sum_mem_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:37:29.065662+00:00
-- url     : https://prove2.me/theorems/57beaf67-9b6e-5ec1-9c78-90c81d52af2c
-- title:
--   Uniq: sum mem low
-- statement:
--   The Uniq construction uses the sum mem low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagVarietyLiftUnique.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagVarietyLiftUnique.lean#L31-L34

import Mathlib
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_f4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyLiftUnique
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
open GlobalTheory.QCoh (freeModule pullbackSections)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open Matrix
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ GlobalTheory.FlagZ.Univ.Uniq
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M] {N : ℕ}

theorem GlobalTheory.FlagZ.Univ.Uniq.sum_mem_low (b : Module.Basis (Fin N) A M) (g : GL (Fin N) A) (l : ℕ) (a : Fin N → A) :
    ∑ i, a i • b i ∈ low b g l ↔ ∀ i : Fin N, l ≤ i → ((g⁻¹).1 *ᵥ a) i = 0 := by sorry
