-- Prove2me | Theorems.hex_d7.hex_a2.Thm_GlobalTheory_eigIdxFiniteTypes_cOf
-- name    : GlobalTheory.eigIdxFiniteTypes_cOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:15:54.933536+00:00
-- url     : https://prove2.me/theorems/d7a2a109-029b-5d92-a34b-36ca5ab6b142
-- title:
--   Global Theory: eig Idx Finite Types c Of
-- statement:
--   The Global Theory construction uses the eig Idx Finite Types c Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigIdxFiniteTypesCOf.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigIdxFiniteTypesCOf.lean#L21-L22

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_53.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigIdxFiniteTypesCOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
open GlobalTheory

theorem GlobalTheory.eigIdxFiniteTypes_cOf (D : D7) (X : DivX D) (π : D.what₂.FT) :
    (eigIdxFiniteTypes D X).cOf π = π := by sorry

attribute [defeq] GlobalTheory.eigIdxFiniteTypes_cOf
