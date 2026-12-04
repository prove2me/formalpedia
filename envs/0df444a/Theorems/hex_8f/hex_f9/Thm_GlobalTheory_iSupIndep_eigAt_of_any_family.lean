-- Prove2me | Theorems.hex_8f.hex_f9.Thm_GlobalTheory_iSupIndep_eigAt_of_any_family
-- name    : GlobalTheory.iSupIndep_eigAt_of_any_family
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:05.146415+00:00
-- url     : https://prove2.me/theorems/8ff91bd1-e84f-5fd4-bbed-22b7b1cc906b
-- title:
--   Global Theory: i Sup Indep eig At of any family
-- statement:
--   The Global Theory construction uses the i Sup Indep eig At of any family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ISupIndepEigAtOfAnyFamily.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ISupIndepEigAtOfAnyFamily.lean#L8-L11

import Mathlib
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_01.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIndepEigAtOfAnyFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col
open GlobalTheory

theorem GlobalTheory.iSupIndep_eigAt_of_any_family (K V I : Type) [Field K] [AddCommGroup V] [Module K V]
    (op : I → Module.End K V) : iSupIndep (eigAt op) := by sorry
