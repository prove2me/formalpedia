-- Prove2me | Theorems.hex_6d.hex_f8.Thm_Formalism_MainNotions_G_ColumnFamilies_finsupp_eq_head_add_tail
-- name    : Formalism.MainNotions.G.ColumnFamilies.finsupp_eq_head_add_tail
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:34:41.664545+00:00
-- url     : https://prove2.me/theorems/6df82b42-c62e-59ab-90fa-cd71fb8c04c4
-- title:
--   Column Families: finsupp eq head add tail
-- statement:
--   The Column Families construction uses the finsupp eq head add tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/RenameMulRenameMemSpanProductBasis.lean#L132-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/RenameMulRenameMemSpanProductBasis.lean#L132-L154

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_bb.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_StandardPathBasisAnyRing
import Definitions.hex_59.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RenameMulRenameMemSpanProductBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.G.ColumnFamilies.finsupp_eq_head_add_tail {N r K : ℕ} (m : Fin N × Fin (r + K) →₀ ℕ) :
    m = (m.comapDomain plVar (headVar_injective N r K).injOn).mapDomain plVar +
      (m.comapDomain tanVar (tailVar_injective N r K).injOn).mapDomain tanVar := by sorry
