-- Prove2me | Theorems.hex_5b.hex_da.Thm_DiscreteGroups_sglob_DzLc_blockUpper_le_normalizer
-- name    : DiscreteGroups.sglob.DzLc.blockUpper_le_normalizer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:18:36.140283+00:00
-- url     : https://prove2.me/theorems/5bdaecdb-6ed8-5dc4-bfde-5a43805d6a3a
-- title:
--   Dz Lc: block Upper le normalizer
-- statement:
--   The Dz Lc construction uses the block Upper le normalizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcPerm.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcPerm.lean#L47-L55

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

theorem DiscreteGroups.sglob.DzLc.blockUpper_le_normalizer (b : Fin N → ℕ) :
    GroundTheory.Automorphic.Iwasawa.blockUpper F N b ≤
      Subgroup.normalizer (GlobalTheory.FiniteGL.unipRadical F b : Set (GL (Fin N) F)) := by sorry
