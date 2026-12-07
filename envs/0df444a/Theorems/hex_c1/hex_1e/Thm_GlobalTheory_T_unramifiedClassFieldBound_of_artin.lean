-- Prove2me | Theorems.hex_c1.hex_1e.Thm_GlobalTheory_T_unramifiedClassFieldBound_of_artin
-- name    : GlobalTheory.T.unramifiedClassFieldBound_of_artin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:58:51.975988+00:00
-- url     : https://prove2.me/theorems/c11e5615-d4d6-5586-975f-713154812f18
-- title:
--   T: unramified Class Field Bound of artin
-- statement:
--   The T construction uses the unramified Class Field Bound of artin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedHomsBoundedByClassNumberOfArtinStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedHomsBoundedByClassNumberOfArtinStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedHomsBoundedByClassNumberOfArtin
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedHomsBoundedByClassNumberOfArtinStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unramifiedClassFieldBound_of_artin : GlobalTheory.Published.GlobalArtinReciprocity → ∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.UnramifiedClassFieldBound i := by sorry
