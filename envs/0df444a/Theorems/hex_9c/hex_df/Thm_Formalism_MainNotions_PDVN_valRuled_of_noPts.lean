-- Prove2me | Theorems.hex_9c.hex_df.Thm_Formalism_MainNotions_PDVN_valRuled_of_noPts
-- name    : Formalism.MainNotions.PDVN.valRuled_of_noPts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:07:48.433457+00:00
-- url     : https://prove2.me/theorems/9cdfbfdf-fd64-58fa-aa0c-f87fefd7f86c
-- title:
--   PDVN: val Ruled of no Pts
-- statement:
--   The PDVN construction uses the val Ruled of no Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FamilyThetaDenominatorValues.lean#L209-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FamilyThetaDenominatorValues.lean#L209-L222

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVN
variable (D : Formalism.BasicNotions.D7)
attribute [instance] PtTie.acgHA PtTie.modHA PtTie.acgLA PtTie.modLA
variable {D}

theorem Formalism.MainNotions.PDVN.valRuled_of_noPts (X : Formalism.MainNotions.ExistsIdealDenominator.Geo D) (h : ∀ i j, IsEmpty (D.nth.Pt i j))
    (e : ∀ i : D.ntw.Tw, 𝓞 D.host.E →+* ℂ_[D.ntw.l i]) : ValRuled X := by sorry
