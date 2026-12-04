-- Prove2me | Theorems.hex_94.hex_14.Thm_GlobalTheory_MemN_exists_nAut_unramified
-- name    : GlobalTheory.MemN.exists_nAut_unramified
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:17:28.425476+00:00
-- url     : https://prove2.me/theorems/94146380-0421-579a-91cd-18751d6adf76
-- title:
--   Mem N: exists n Aut unramified
-- statement:
--   The Mem N construction uses the exists n Aut unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAutomorphicUnipotentLabels.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAutomorphicUnipotentLabels.lean#L9-L15

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_df.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicUnipotentLabels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN

theorem GlobalTheory.MemN.exists_nAut_unramified (B : Base) (C : Cols B) (W : RowsRest B C) (nd : NData B.R B.host W.what₂)
    (h : IsEmpty nd.Loc) : ∃ A : NAut nd, (∀ k w (p : A.LP w), A.items₂ k w p = (X - 1) ^ A.lpDim p) ∧
      ∀ w (p : A.LP w) σ, A.inePol p σ = (X - 1) ^ A.lpDim p := by sorry
