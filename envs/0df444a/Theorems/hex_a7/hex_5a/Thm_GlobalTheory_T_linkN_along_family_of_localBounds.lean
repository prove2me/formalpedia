-- Prove2me | Theorems.hex_a7.hex_5a.Thm_GlobalTheory_T_linkN_along_family_of_localBounds
-- name    : GlobalTheory.T.linkN_along_family_of_localBounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:10:35.611586+00:00
-- url     : https://prove2.me/theorems/a75afe60-8c27-595d-8529-fe70e6c43fd5
-- title:
--   T: link N along family of local Bounds
-- statement:
--   The T construction uses the link N along family of local Bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinkNAlongFamilyOfLocalBoundsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinkNAlongFamilyOfLocalBoundsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinkNAlongFamilyOfLocalBounds
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinkNAlongFamilyOfLocalBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.linkN_along_family_of_localBounds : ∀ {eps : ℝ} (Fm : FamP eps), ConclF Fm → Formalism.MainNotions.LinkN Fm := by sorry
