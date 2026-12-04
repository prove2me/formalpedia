-- Prove2me | Theorems.hex_ab.hex_81.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_IntM_add
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.IntM.add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:18.920607+00:00
-- url     : https://prove2.me/theorems/ab817e9d-ecd5-5574-9a7c-74a0d8bd9081
-- title:
--   Int M: add
-- statement:
--   The Int M construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocLaw.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocLaw.lean#L16-L17

import Definitions.hex_92.hex_ca.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets
import Definitions.hex_1a.hex_10.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocLaw
import Theorems.hex_74.hex_8c.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_SmM_add
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {r d c : ℕ}
  {δ : (Cv v)ˣ →* ℂˣ}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.IntM.add {a b : Type} {x y : Matrix a b (Cv v)} (hx : IntM x) (hy : IntM y) :
    IntM (x + y) := by sorry
