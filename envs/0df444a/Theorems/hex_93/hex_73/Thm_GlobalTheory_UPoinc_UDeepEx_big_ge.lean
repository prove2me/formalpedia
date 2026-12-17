-- Prove2me | Theorems.hex_93.hex_73.Thm_GlobalTheory_UPoinc_UDeepEx_big_ge
-- name    : GlobalTheory.UPoinc.UDeepEx.big_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:14:48.693658+00:00
-- url     : https://prove2.me/theorems/9373a035-8da4-5743-a491-bfa8c5f3d1d9
-- title:
--   UDeep Ex: big ge
-- statement:
--   The UDeep Ex construction uses the big ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUdeep.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUdeep.lean#L23-L44

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleSymmetryHypothesisOfPolAVPullback
import Definitions.hex_d0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisationModelFiniteExtension
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelNormalisationDedekind
import Definitions.hex_ca.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithBaseFiniteContainingRootOfUnityStatement
import Definitions.hex_9d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelGenericFibreGaloisExtensionStatement
import Definitions.hex_cf.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureGenericFibreSpreadsFgSubalgebraStatement
import Definitions.hex_67.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaLabelCommonGenericFibrePullbackStatement
import Definitions.hex_99.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUdeep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.UDeepEx

theorem GlobalTheory.UPoinc.UDeepEx.big_ge (g n : ℕ) (hn : 2 ≤ n) (B : ℕ) : ∃ k j₁ : ℕ, 2 ≤ k ∧ B ≤ (n ^ k) ^ 2 ∧ 1 ≤ j₁ ∧ ∀ j ≥ j₁,
    ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω),
      S.g = g → S.N = (n ^ k) ^ 2 → S.r = n ^ j → S.Big := by sorry
