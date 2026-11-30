-- Prove2me | Theorems.hex_6a.hex_12.Thm_GlobalTheory_ZH_RatModel_exists_isIso_morphismRestrict_of_isHom_id
-- name    : GlobalTheory.ZH.RatModel.exists_isIso_morphismRestrict_of_isHom_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:27:55.313834+00:00
-- url     : https://prove2.me/theorems/6a12fab3-994c-5111-bd75-b58433a27a09
-- title:
--   Rat Model: exists is Iso morphism Restrict of is Hom id
-- statement:
--   The Rat Model construction uses the exists is Iso morphism Restrict of is Hom id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsoMorphismRestrictOfIsHomId.lean#L12-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsoMorphismRestrictOfIsHomId.lean#L12-L44

import Mathlib
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoMorphismRestrictOfLocalDominantSections
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_33.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsoMorphismRestrictOfIsHomId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.ZH
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points

theorem GlobalTheory.ZH.RatModel.exists_isIso_morphismRestrict_of_isHom_id : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (Y M : RatModel o Ω) (q : Y.Z ⟶ M.Z), M.IsHom Y (AlgHom.id o Ω) q → ∃ U : M.Z.Opens, (U : Set M.Z).Nonempty ∧ IsIso (q ∣_ U) := by sorry
