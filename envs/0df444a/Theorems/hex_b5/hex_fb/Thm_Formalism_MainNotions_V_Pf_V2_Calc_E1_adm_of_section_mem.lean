-- Prove2me | Theorems.hex_b5.hex_fb.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_adm_of_section_mem
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.E1.adm_of_section_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:06:53.473619+00:00
-- url     : https://prove2.me/theorems/b5fbad68-cb97-5b6f-9628-80b32a87cf01
-- title:
--   E1: adm of section mem
-- statement:
--   The E1 construction uses the adm of section mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerAdditivityExactSequence.lean#L324-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerAdditivityExactSequence.lean#L324-L335

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E1
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {F' F F'' : GMod B R k} (S : SES F' F F'') (s : R) (d : Deg k)

theorem Formalism.MainNotions.V.Pf.V2.Calc.E1.adm_of_section_mem [IsLocalRing B] (𝒜 : Deg k → Submodule B R) {ts : List (Deg k × R)}
    {J J' : Ideal R} (h : admitted 𝒜 ((d, s) :: ts) J) (hJ : J ≤ J') (hs : s ∈ J') :
    admitted 𝒜 ts J' := by sorry
