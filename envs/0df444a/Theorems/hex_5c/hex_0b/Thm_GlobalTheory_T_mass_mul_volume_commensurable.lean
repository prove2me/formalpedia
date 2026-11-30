-- Prove2me | Theorems.hex_5c.hex_0b.Thm_GlobalTheory_T_mass_mul_volume_commensurable
-- name    : GlobalTheory.T.mass_mul_volume_commensurable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:15.804981+00:00
-- url     : https://prove2.me/theorems/5c0b410a-9dbd-5366-b19b-6219e2053560
-- title:
--   T: mass mul volume commensurable
-- statement:
--   The T construction uses the mass mul volume commensurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MassMulVolumeCommensurableStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MassMulVolumeCommensurableStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurable
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_34.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurableStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKCount
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mass_mul_volume_commensurable : ∀ {G : Type} [Group G] (Γ' T C C' : Subgroup G), C ≤ T → C' ≤ T → C.relIndex C' ≠ 0 → C'.relIndex C ≠ 0 → (∀ t ∈ T, ((Γ' ⊓ C.map (MulAut.conj t).toMonoidHom : Subgroup G) : Set G).Finite) → (∀ t ∈ T, ((Γ' ⊓ C'.map (MulAut.conj t).toMonoidHom : Subgroup G) : Set G).Finite) → massC Γ' T C' * vol C C' = massC Γ' T C := by sorry
