-- Prove2me | Theorems.hex_8a.hex_04.Thm_DiscreteGroups_sglob_DzIso_exists_of_mem_KOne
-- name    : DiscreteGroups.sglob.DzIso.exists_of_mem_KOne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:46:04.783821+00:00
-- url     : https://prove2.me/theorems/8a044ffe-c84f-54b1-9980-ba59010997a5
-- title:
--   Dz Iso: exists of mem KOne
-- statement:
--   The Dz Iso construction uses the exists of mem KOne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsOfMemKOne.lean#L158-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsOfMemKOne.lean#L158-L171

import Mathlib
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSplitPlace
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_9d.hex_15.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsOfMemKOne
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Filter Topology GlobalTheory.GLp GlobalTheory.SplitWeil
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzIso
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)}
variable {g : ℕ} [Fact g.Prime] (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
include hi

theorem DiscreteGroups.sglob.DzIso.exists_of_mem_KOne {n : ℕ} {m : GL (Fin n) (w.adicCompletion E)}
    (hm : m ∈ KOne (w.adicCompletion E) (Fin n)) :
    ∃ k : GL (Fin n) ℤ_[g], red g n k = 1 ∧ Matrix.GeneralLinearGroup.map i.toRingHom (inc g n k) = m := by sorry
