-- Prove2me | Theorems.hex_92.hex_c7.Thm_DiscreteGroups_sglob_DzLc_conj_mem_unipRadical
-- name    : DiscreteGroups.sglob.DzLc.conj_mem_unipRadical
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:19:23.579186+00:00
-- url     : https://prove2.me/theorems/92c7b015-7e51-47b6-8d81-8fa88d69a17d
-- title:
--   Dz Lc: conj mem unip Radical
-- statement:
--   The Dz Lc construction uses the conj mem unip Radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcPerm.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcPerm.lean#L23-L39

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

theorem DiscreteGroups.sglob.DzLc.conj_mem_unipRadical {b : Fin N → ℕ} {p u : GL (Fin N) F}
    (hp : (p : Matrix (Fin N) (Fin N) F).BlockTriangular b) (hu : u ∈ GlobalTheory.FiniteGL.unipRadical F b) :
    p * u * p⁻¹ ∈ GlobalTheory.FiniteGL.unipRadical F b := by sorry
