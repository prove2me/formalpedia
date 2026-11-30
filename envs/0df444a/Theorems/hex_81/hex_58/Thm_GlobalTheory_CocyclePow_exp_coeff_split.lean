-- Prove2me | Theorems.hex_81.hex_58.Thm_GlobalTheory_CocyclePow_exp_coeff_split
-- name    : GlobalTheory.CocyclePow.exp_coeff_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:52:13.978134+00:00
-- url     : https://prove2.me/theorems/8158115b-0989-5731-a68b-8c39ec84bdff
-- title:
--   Cocycle Pow: exp coeff split
-- statement:
--   The Cocycle Pow construction uses the exp coeff split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupCocycleLthPowerCoboundaryModMaximal.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupCocycleLthPowerCoboundaryModMaximal.lean#L39-L51

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_50.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEnd
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_68.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximal
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0b.hex_94.Thm_GlobalTheory_PlaceProj_IsLim_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowVal GlobalTheory.RowVal.EndCalc ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
open GlobalTheory GlobalTheory.CocyclePow
open MvPowerSeries
variable {C R : Type} [Field C] [CommRing R] [Algebra C R]

theorem GlobalTheory.CocyclePow.exp_coeff_split (G : PowerSeries R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1 + 1), ((k.factorial : C))⁻¹ • PowerSeries.coeff (n + 1) ((PowerSeries.X * G) ^ k) =
      ∑ k ∈ Finset.range n, (((k + 2).factorial : C))⁻¹ • PowerSeries.coeff (n - (k + 1)) (G ^ (k + 2)) +
        PowerSeries.coeff n G := by sorry
