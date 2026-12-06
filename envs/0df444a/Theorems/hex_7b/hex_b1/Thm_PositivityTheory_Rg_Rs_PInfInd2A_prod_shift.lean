-- Prove2me | Theorems.hex_7b.hex_b1.Thm_PositivityTheory_Rg_Rs_PInfInd2A_prod_shift
-- name    : PositivityTheory.Rg.Rs.PInfInd2A.prod_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:22:35.920519+00:00
-- url     : https://prove2.me/theorems/7bb190a6-3551-5877-bd84-5314073f8d89
-- title:
--   PInf Ind2 A: prod shift
-- statement:
--   The PInf Ind2 A construction uses the prod shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/InfInd2Holds.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/InfInd2Holds.lean#L15-L21

import Definitions.hex_da.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_CasimirOnParabolicInduction
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_76.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_InfInd2Holds
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin GlobalTheory.BCWords
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.PInfInd2A
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.Rg.Rs.PInfInd2A.prod_shift (M₁ M₂ : Multiset ℂ) (z₁ z₂ u : ℂ) (r s : ℕ) :
    (((M₁.map (· + z₁)).map (u - (s : ℂ) / 2 + ·)).prod * ((M₂.map (· + z₂)).map (u + (r : ℂ) / 2 + ·)).prod) =
      ((M₁.map (· + (z₁ - (s : ℂ) / 2)) + M₂.map (· + (z₂ + (r : ℂ) / 2))).map (u + ·)).prod := by sorry
