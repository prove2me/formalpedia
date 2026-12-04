-- Prove2me | Theorems.hex_4c.hex_da.Thm_DiscreteGroups_sglob_DzRed_conj_mem_unipB
-- name    : DiscreteGroups.sglob.DzRed.conj_mem_unipB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:08:55.234273+00:00
-- url     : https://prove2.me/theorems/4cdac491-3791-5ece-9035-b1a4dfb681c4
-- title:
--   Dz Red: conj mem unip B
-- statement:
--   The Dz Red construction uses the conj mem unip B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedSupp.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedSupp.lean#L26-L31

import Mathlib
import Definitions.hex_9d.hex_15.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsOfMemKOne
import Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
import Definitions.hex_49.hex_7f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcIso
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_15.hex_a3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedSupp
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
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F : Type} [Field F] {n : ℕ}

theorem DiscreteGroups.sglob.DzRed.conj_mem_unipB (δ : Fin n → Fˣ) {u : GL (Fin n) F} (hu : u ∈ unipB F (Fin n)) :
    Iwasawa.diagGL F n δ * u * (Iwasawa.diagGL F n δ)⁻¹ ∈ unipB F (Fin n) := by sorry
