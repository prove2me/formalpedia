-- Prove2me | Theorems.hex_8b.hex_d8.Thm_DiscreteGroups_sglob_DzFp_permConj_apply
-- name    : DiscreteGroups.sglob.DzFp.permConj_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:49:03.617282+00:00
-- url     : https://prove2.me/theorems/8bd81ba7-4c2a-55c7-83a4-8170cc3d598b
-- title:
--   Dz Fp: perm Conj apply
-- statement:
--   The Dz Fp construction uses the perm Conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L173-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L173-L177

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k]

theorem DiscreteGroups.sglob.DzFp.permConj_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : GL (Fin n) k) (r c : Fin n) :
    (((GroundTheory.Automorphic.permGL k σ)⁻¹ * M * GroundTheory.Automorphic.permGL k σ : GL (Fin n) k) :
      Matrix (Fin n) (Fin n) k) r c = (M : Matrix (Fin n) (Fin n) k) (σ r) (σ c) := by sorry
