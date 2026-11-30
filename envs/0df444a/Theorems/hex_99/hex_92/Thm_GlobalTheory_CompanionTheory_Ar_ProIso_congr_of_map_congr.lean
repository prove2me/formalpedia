-- Prove2me | Theorems.hex_99.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_ProIso_congr_of_map_congr
-- name    : GlobalTheory.CompanionTheory.Ar.ProIso.congr_of_map_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:52:00.237163+00:00
-- url     : https://prove2.me/theorems/9992ba2a-6454-566a-bedb-6f88cc376259
-- title:
--   Pro Iso: congr of map congr
-- statement:
--   The Pro Iso construction uses the congr of map congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsSectionLevel.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsSectionLevel.lean#L28-L31

import Mathlib
import Definitions.hex_f3.hex_c2.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
import Definitions.hex_0b.hex_45.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSectionLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
variable {O : Type} [CommRing O] {L L' : Type} [AddCommGroup L] [Module O L] [AddCommGroup L']
  [Module O L'] {B : LinearMap.BilinForm ℤ L} {B' : LinearMap.BilinForm ℤ L'}

theorem GlobalTheory.CompanionTheory.Ar.ProIso.congr_of_map_congr (f : ProIso O B B') {n : ℕ} (hn : 0 < n) {x x' : L} {e : L'}
    (h : f.a n x = f.a n x' + n • e) : ∃ d, x = x' + n • d := by sorry
