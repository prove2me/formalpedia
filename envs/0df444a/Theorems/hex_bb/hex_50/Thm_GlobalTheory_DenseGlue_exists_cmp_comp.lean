-- Prove2me | Theorems.hex_bb.hex_50.Thm_GlobalTheory_DenseGlue_exists_cmp_comp
-- name    : GlobalTheory.DenseGlue.exists_cmp_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:09:51.418313+00:00
-- url     : https://prove2.me/theorems/bb502ed3-d4c5-5f38-bcb7-40a50859bf0c
-- title:
--   Dense Glue: exists cmp comp
-- statement:
--   The Dense Glue construction uses the exists cmp comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean#L273-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean#L273-L299

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue

theorem GlobalTheory.DenseGlue.exists_cmp_comp {P : Scheme.{0}} {D W₁ W₂ : P.Opens} {L M L₀ : LB P} (h₀ : IsOn D L₀)
    (v : Cmp W₁ L L₀) (v' : Cmp W₂ M L₀) (hv : IsoOn W₁ L L₀ v) (hv' : IsoOn W₂ M L₀ v')
    (h₁ : ∀ a, ∀ x ∈ D, x ∈ L.U a → x ∈ W₁) (h₂ : ∀ b, ∀ x ∈ D, x ∈ M.U b → x ∈ W₂)
    (s₁ : ∀ a, ∀ x ∈ L.U a, gm (𝟙 P) x _ (L.g a a) = 1) (s₂ : ∀ a, ∀ x ∈ M.U a, gm (𝟙 P) x _ (M.g a a) = 1) :
    ∃ u : Cmp D L M, ∀ x ∈ D, ∀ a b d, x ∈ L.U a → x ∈ M.U b → x ∈ L₀.U d →
      gm (𝟙 P) x _ (u a b) * gm (𝟙 P) x _ (v' b d) = gm (𝟙 P) x _ (v a d) := by sorry
