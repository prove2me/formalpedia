-- Prove2me | Theorems.hex_bd.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_HT_Lagr_exists_smul_mem
-- name    : GlobalTheory.CompanionTheory.Ar.HT.Lagr.exists_smul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:43:14.648272+00:00
-- url     : https://prove2.me/theorems/bdb04a70-64a1-5434-9bbb-dec579644a8c
-- title:
--   Lagr: exists smul mem
-- statement:
--   The Lagr construction uses the exists smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L15-L28

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_exists_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.Lagr
variable {O : Type} [CommRing O] [IsDomain O]

theorem GlobalTheory.CompanionTheory.Ar.HT.Lagr.exists_smul_mem {Q : Type} [AddCommGroup Q] [Module O Q]
    (hQ : Module.rank O Q < Cardinal.aleph0) (P : Submodule O Q)
    (h : Module.finrank O Q ≤ Module.finrank O P) (y : Q) : ∃ a : O, a ≠ 0 ∧ a • y ∈ P := by sorry
