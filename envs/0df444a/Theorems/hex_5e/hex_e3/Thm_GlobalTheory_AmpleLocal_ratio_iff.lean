-- Prove2me | Theorems.hex_5e.hex_e3.Thm_GlobalTheory_AmpleLocal_ratio_iff
-- name    : GlobalTheory.AmpleLocal.ratio_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:23:17.920795+00:00
-- url     : https://prove2.me/theorems/5ee38513-86a0-42d0-aa03-ede6af270393
-- title:
--   Ample Local: ratio iff
-- statement:
--   The Ample Local construction uses the ratio iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RelAmpleOfLocallyOnBase.lean#L282-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RelAmpleOfLocallyOnBase.lean#L282-L299

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
variable {P : LB Y}
variable {γ : Y → P.ι} (hγ : ∀ y, y ∈ P.U (γ y))
include hγ

theorem GlobalTheory.AmpleLocal.ratio_iff (s t : LB.Sec P) (r : Γ(Y, nonzeroLocus s)) :
    (∀ k, (Y.presheaf.map (homOfLE (inf_le_right : nonzeroLocus s ⊓ P.U k ≤ P.U k)).op).hom (t.f k) =
      (Y.presheaf.map (homOfLE (inf_le_left : nonzeroLocus s ⊓ P.U k ≤ nonzeroLocus s)).op).hom r *
        (Y.presheaf.map (homOfLE (inf_le_right : nonzeroLocus s ⊓ P.U k ≤ P.U k)).op).hom (s.f k)) ↔
    ∀ y ∈ nonzeroLocus s, gs (𝟙 Y) y _ r = (sv γ t * inv (sv γ s)) y := by sorry
