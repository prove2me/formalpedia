-- Prove2me | Theorems.hex_ac.hex_da.Thm_P2M_CompanionTheory_ThKR_pos_hom__f591fc5dc225
-- name    : P2M_CompanionTheory_ThKR_pos_hom__f591fc5dc225
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:44.003954+00:00
-- url     : https://prove2.me/theorems/acda8629-c841-5081-b7d5-3b6c54c870b7
-- title:
--   P2 M Companion Theory Th KR pos hom  f591fc5dc225: P2 M Companion Theory Th KR pos hom  f591fc5dc225
-- statement:
--   The P2 M Companion Theory Th KR pos hom  f591fc5dc225 construction uses the P2 M Companion Theory Th KR pos hom  f591fc5dc225 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelAbs.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelAbs.lean#L71-L73

import Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
import Definitions.hex_e8.hex_d7.Def_CompanionTheory_ThickeningEstimates_SiegelDomainEstimates_LeHeightOfIsTorusElt
import Definitions.hex_aa.hex_bc.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelAbs
import Theorems.hex_a0.hex_aa.Thm_CompanionTheory_ThKEst_Sieg_rId_add
import Theorems.hex_51.hex_de.Thm_CompanionTheory_ThKEst_Sieg_rId_inf
import Theorems.hex_79.hex_de.Thm_CompanionTheory_ThKEst_Sieg_rId_snd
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

theorem P2M_CompanionTheory_ThKR_pos_hom__f591fc5dc225 {H : Type} [Group H] (δ : H →* ℝ≥0) (p : H) : 0 < δ p := by sorry

alias «CompanionTheory».«ThKR».«pos_hom'» := P2M_CompanionTheory_ThKR_pos_hom__f591fc5dc225
