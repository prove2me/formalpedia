-- Prove2me | Theorems.hex_93.hex_2d.Thm_DiscreteGroups_sglob_DzLc_exists_perm_conj
-- name    : DiscreteGroups.sglob.DzLc.exists_perm_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:32:40.446506+00:00
-- url     : https://prove2.me/theorems/932dc487-00f1-50ec-aa1d-76998de6767e
-- title:
--   Dz Lc: exists perm conj
-- statement:
--   The Dz Lc construction uses the exists perm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcPerm.lean#L80-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcPerm.lean#L80-L163

import Mathlib
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_cd.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcPerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzLc
variable {F : Type} [Field F] {N : ℕ}

theorem DiscreteGroups.sglob.DzLc.exists_perm_conj {s : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin N)
    (he : GlobalTheory.SmGL.unipRad F e ≠ ⊥) :
    ∃ (Q : GL (Fin N) F) (a : ℕ), 0 < a ∧ a < N ∧
      ∀ x ∈ GlobalTheory.FiniteGL.unipRadical F (GlobalTheory.FiniteGL.twoBlocks N a), Q * x * Q⁻¹ ∈ GlobalTheory.SmGL.unipRad F e := by sorry
