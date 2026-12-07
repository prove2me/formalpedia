-- Prove2me | Theorems.hex_c7.hex_e6.Thm_PositivityTheory_Mix_psiUnr_of_not_le
-- name    : PositivityTheory.Mix.psiUnr_of_not_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:59:47.043029+00:00
-- url     : https://prove2.me/theorems/c7e6ec82-952f-5883-a1a3-2d38994026dc
-- title:
--   Mix: psi Unr of not le
-- statement:
--   The Mix construction uses the psi Unr of not le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/PsiUnrOfNotLe.lean#L13-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/PsiUnrOfNotLe.lean#L13-L62

import Definitions.hex_75.hex_fc.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_CompFinLiftE
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_38.hex_bf.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PsiUnrOfNotLe
import Theorems.hex_90.hex_30.Thm_GlobalTheory_BaseGoodPlace_psiUnr_of_not_le
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Mix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.Idele WithZero
open GlobalTheory.StdDual (codiff codiff_ne_zero)
variable {F : Type} [Field F] [NumberField F]

theorem PositivityTheory.Mix.psiUnr_of_not_le {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (v : HeightOneSpectrum (𝓞 F))
    (hv : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) : PsiUnr ψ v := by sorry
