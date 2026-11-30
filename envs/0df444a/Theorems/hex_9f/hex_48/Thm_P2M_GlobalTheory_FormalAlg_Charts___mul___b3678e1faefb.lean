-- Prove2me | Theorems.hex_9f.hex_48.Thm_P2M_GlobalTheory_FormalAlg_Charts___mul___b3678e1faefb
-- name    : P2M_GlobalTheory_FormalAlg_Charts___mul___b3678e1faefb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:57:54.14982+00:00
-- url     : https://prove2.me/theorems/9f488d8c-5804-440a-a5c8-42e44c786d44
-- title:
--   P2 M Global Theory Formal Alg Charts   mul   b3678e1faefb: P2 M Global Theory Formal Alg Charts   mul   b3678e1faefb
-- statement:
--   The P2 M Global Theory Formal Alg Charts   mul   b3678e1faefb construction uses the P2 M Global Theory Formal Alg Charts   mul   b3678e1faefb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ProjectiveNotIsUnit.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ProjectiveNotIsUnit.lean#L80-L86

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.FormalAlg
variable {R : Type} [CommRing R] {I : Ideal R}
  {Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
  {β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left} {n : ℕ}

theorem P2M_GlobalTheory_FormalAlg_Charts___mul___b3678e1faefb (C : Charts I Y β n) (i j : Fin (n + 1)) :
    rs (Y 0).left (inf_le_left : C.D 0 i ⊓ C.D 0 j ≤ C.D 0 i) (C.ρ 0 i j) *
      rs (Y 0).left (inf_le_right : C.D 0 i ⊓ C.D 0 j ≤ C.D 0 j) (C.ρ 0 j i) = 1 := by sorry

alias «GlobalTheory».«FormalAlg».«Charts».«ρ_mul_ρ» := P2M_GlobalTheory_FormalAlg_Charts___mul___b3678e1faefb
