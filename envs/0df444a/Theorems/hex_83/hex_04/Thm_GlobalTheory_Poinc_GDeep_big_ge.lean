-- Prove2me | Theorems.hex_83.hex_04.Thm_GlobalTheory_Poinc_GDeep_big_ge
-- name    : GlobalTheory.Poinc.GDeep.big_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:27:51.459193+00:00
-- url     : https://prove2.me/theorems/83048263-fd7e-55ff-9ad7-48a7e8dca8cc
-- title:
--   GDeep: big ge
-- statement:
--   The GDeep construction uses the big ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LbIsoPullComp.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LbIsoPullComp.lean#L20-L41

import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Mathlib
import Definitions.hex_2e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothProjectiveStalkFactorial
import Definitions.hex_aa.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleSymmetryHypothesisOfPolAVPullbackStatement
import Definitions.hex_4f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelEighthPowerGaloisExtStatement
import Definitions.hex_b6.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalEndOfEighthPowerOfPolAVPullbackStatement
import Definitions.hex_67.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaLabelCommonGenericFibrePullbackStatement
import Definitions.hex_70.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisationModelFiniteExtensionStatement
import Definitions.hex_a1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoPullComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.GDeep

theorem GlobalTheory.Poinc.GDeep.big_ge (g n : ℕ) (hn : 2 ≤ n) (B : ℕ) : ∃ k j₁ : ℕ, 2 ≤ k ∧ B ≤ (n ^ k) ^ 2 ∧ 1 ≤ j₁ ∧ ∀ j ≥ j₁,
    ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω),
      S.g = g → S.N = (n ^ k) ^ 2 → S.r = n ^ j → S.Big := by sorry
