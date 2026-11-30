-- Prove2me | Theorems.hex_d3.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_HT_Lagr_finrank_range_add_ker
-- name    : GlobalTheory.CompanionTheory.Ar.HT.Lagr.finrank_range_add_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:43:18.977148+00:00
-- url     : https://prove2.me/theorems/d308d4e2-8d4d-5c68-a460-706db4500cf1
-- title:
--   Lagr: finrank range add ker
-- statement:
--   The Lagr construction uses the finrank range add ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L32-L39

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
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
variable {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M]

theorem GlobalTheory.CompanionTheory.Ar.HT.Lagr.finrank_range_add_ker {M' : Type} [AddCommGroup M'] [Module O M'] (f : M →ₗ[O] M') :
    Module.finrank O (LinearMap.range f) + Module.finrank O (LinearMap.ker f) =
      Module.finrank O M := by sorry
