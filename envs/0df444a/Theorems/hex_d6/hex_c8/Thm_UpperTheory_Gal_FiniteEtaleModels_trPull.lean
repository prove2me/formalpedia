-- Prove2me | Theorems.hex_d6.hex_c8.Thm_UpperTheory_Gal_FiniteEtaleModels_trPull
-- name    : UpperTheory.Gal.FiniteEtaleModels.trPull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T05:07:01.069561+00:00
-- url     : https://prove2.me/theorems/d6c860f8-ddc6-5fff-9aa1-2760f17732fa
-- title:
--   Finite Etale Models: tr Pull
-- statement:
--   The Finite Etale Models construction uses the tr Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/ATrPull.lean#L18-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/ATrPull.lean#L18-L130

import Mathlib
import Definitions.hex_6f.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_GalOfKer
import Definitions.hex_58.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeTranslateHarrisTaylorPullbackBase
import Definitions.hex_b6.hex_c1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_ATrPull
import Theorems.hex_3e.hex_a8.Thm_GlobalTheory_UPel_HT_HeckeAd_mem_heckeSubA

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
open GlobalTheory.UPel.HT.Hecke.PullHecke
open GlobalTheory.UPel.HT.HeckeAd (IsTranslA heckeSubA mem_heckeSubA)
attribute [local instance] Over.cartesianMonoidalCategory
open UpperTheory UpperTheory.Gal UpperTheory.Gal.FiniteEtaleModels

theorem UpperTheory.Gal.FiniteEtaleModels.trPull : TrPull := by sorry
