-- Prove2me | Theorems.hex_c0.hex_42.Thm_GroundTheory_Global_FirstInequality_comap_sUnitsToSIdeles_powerSubgroup
-- name    : GroundTheory.Global.FirstInequality.comap_sUnitsToSIdeles_powerSubgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:45:34.936682+00:00
-- url     : https://prove2.me/theorems/c042aa99-abae-5343-ba59-6c316c850e0f
-- title:
--   First Inequality: comap s Units To SIdeles power Subgroup
-- statement:
--   The First Inequality construction uses the comap s Units To SIdeles power Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/IndexRangePowMonoidHomAdicCompletionMulNorm.lean#L85-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/IndexRangePowMonoidHomAdicCompletionMulNorm.lean#L85-L130

import Mathlib
import Definitions.hex_08.hex_b6.Def_GroundTheory_GlobalFields_ExistenceTheorem_PowerIndex
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
import Definitions.hex_a1.hex_ac.Def_GroundTheory_GlobalFields_IdeleGroups_IndexFormula
import Definitions.hex_04.hex_de.Def_GroundTheory_GlobalFields_IdeleGroups_IndexProductFormula
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_68.hex_e6.Def_GroundTheory_GlobalFields_ExistenceTheorem_IndexRangePowMonoidHomAdicCompletionMulNorm
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IdeleGroup
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

theorem GroundTheory.Global.FirstInequality.comap_sUnitsToSIdeles_powerSubgroup (hFI : FirstInequality.{u})
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hJ : (diagonal K).range ⊔ sIdeles S = ⊤) :
    ((powerSubgroup n S ∅).subgroupOf (sIdeles S)).comap (sUnitsToSIdeles S) =
      (powMonoidHom n : S.unit K →* S.unit K).range := by sorry
