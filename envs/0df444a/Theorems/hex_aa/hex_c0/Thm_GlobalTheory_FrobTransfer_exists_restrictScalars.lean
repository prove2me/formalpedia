-- Prove2me | Theorems.hex_aa.hex_c0.Thm_GlobalTheory_FrobTransfer_exists_restrictScalars
-- name    : GlobalTheory.FrobTransfer.exists_restrictScalars
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:27:47.416739+00:00
-- url     : https://prove2.me/theorems/aac049cc-a110-5d3e-b166-48fa7c900123
-- title:
--   Frob Transfer: exists restrict Scalars
-- statement:
--   The Frob Transfer construction uses the exists restrict Scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeIdealMapEqTransfer.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeIdealMapEqTransfer.lean#L109-L114

import Mathlib
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_6c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeIdealMapEqTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.Mem.Fld GlobalTheory.Published
open scoped Pointwise
open GlobalTheory GlobalTheory.FrobTransfer
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {N : Type} [Field N] [NumberField N] [Algebra L N] [Algebra K N] [IsScalarTower K L N]
omit [NumberField K] [NumberField L] [NumberField N]

theorem GlobalTheory.FrobTransfer.exists_restrictScalars [Normal K L] (g : N ≃ₐ[K] N) (hg : AlgEquiv.restrictNormalHom L g = 1) :
    ∃ τ : N ≃ₐ[L] N, τ.restrictScalars K = g := by sorry
