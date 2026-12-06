-- Prove2me | Theorems.hex_76.hex_ef.Thm_GlobalTheory_T_hodgeTateJumpsReading_rowAdm
-- name    : GlobalTheory.T.hodgeTateJumpsReading_rowAdm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:38:42.0787+00:00
-- url     : https://prove2.me/theorems/76ef227c-9c58-5d00-8986-80af56607373
-- title:
--   T: hodge Tate Jumps Reading row Adm
-- statement:
--   The T construction uses the hodge Tate Jumps Reading row Adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeTateJumpsReadingRowAdmStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeTateJumpsReadingRowAdmStatement.lean#L6-L7

import Mathlib
import Definitions.hex_40.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateJumpsReadingRowAdm
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_29.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateJumpsReadingRowAdmStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodgeTateJumpsReading_rowAdm : ∀ D : D7, AdmissibleParameterJ.AdmRead D := by sorry
