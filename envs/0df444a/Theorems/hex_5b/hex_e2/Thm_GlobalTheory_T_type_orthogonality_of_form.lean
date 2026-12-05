-- Prove2me | Theorems.hex_5b.hex_e2.Thm_GlobalTheory_T_type_orthogonality_of_form
-- name    : GlobalTheory.T.type_orthogonality_of_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:02:11.552865+00:00
-- url     : https://prove2.me/theorems/5be2deb8-8be8-53dd-8d4a-a0ed4d63bc12
-- title:
--   T: type orthogonality of form
-- statement:
--   The T construction uses the type orthogonality of form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthogonalityOfFormStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthogonalityOfFormStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthogonalityOfForm
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_94.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthogonalityOfFormStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.type_orthogonality_of_form : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), ∀ i : D.nd.Loc, MtForm D P.M i → GlobalTheory.ThetaExh.TypeOrth D.nd D.naut i := by sorry
