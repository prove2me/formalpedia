-- Prove2me | Theorems.hex_63.hex_d9.Thm_CompanionTheory_ThKR_card_infinitePlace
-- name    : CompanionTheory.ThKR.card_infinitePlace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:17:35.399787+00:00
-- url     : https://prove2.me/theorems/63d92c21-edc1-57d6-9153-659b0f5ce4ed
-- title:
--   Th KR: card infinite Place
-- statement:
--   The Th KR construction uses the card infinite Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelAbs.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelAbs.lean#L34-L38

import Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
import Definitions.hex_e8.hex_d7.Def_CompanionTheory_ThickeningEstimates_SiegelDomainEstimates_LeHeightOfIsTorusElt
import Definitions.hex_aa.hex_bc.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelAbs
import Theorems.hex_a0.hex_aa.Thm_CompanionTheory_ThKEst_Sieg_rId_add
import Theorems.hex_51.hex_de.Thm_CompanionTheory_ThKEst_Sieg_rId_inf
import Theorems.hex_79.hex_de.Thm_CompanionTheory_ThKEst_Sieg_rId_snd
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_4e.hex_56.Thm_P2M_CompanionTheory_ThKEst_Sieg_rId_zero__95fadfe44b40

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open CompanionTheory.ThKEst (rId)
open CompanionTheory.ThKEst.Sieg (rId_add rId_zero' rId_snd rId_inf)
open CompanionTheory CompanionTheory.ThKR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}

theorem CompanionTheory.ThKR.card_infinitePlace [IsTotallyReal F] : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by sorry
