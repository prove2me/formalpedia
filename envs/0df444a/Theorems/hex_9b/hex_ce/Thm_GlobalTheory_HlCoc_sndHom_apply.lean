-- Prove2me | Theorems.hex_9b.hex_ce.Thm_GlobalTheory_HlCoc_sndHom_apply
-- name    : GlobalTheory.HlCoc.sndHom_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T02:00:36.055285+00:00
-- url     : https://prove2.me/theorems/9bce35af-fe44-47be-87d3-44a06aad6afd
-- title:
--   Hl Coc: snd Hom apply
-- statement:
--   The Hl Coc construction uses the snd Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueCocycle.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueCocycle.lean#L37-L37

import Mathlib
import Definitions.hex_86.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HlCoc
open Topology
variable {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]

theorem GlobalTheory.HlCoc.sndHom_apply (p : SD M G) : sndHom p = p.2 := by sorry

attribute [defeq] GlobalTheory.HlCoc.sndHom_apply
