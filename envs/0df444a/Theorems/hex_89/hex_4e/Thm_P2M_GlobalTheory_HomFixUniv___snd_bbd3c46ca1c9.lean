-- Prove2me | Theorems.hex_89.hex_4e.Thm_P2M_GlobalTheory_HomFixUniv___snd_bbd3c46ca1c9
-- name    : P2M_GlobalTheory_HomFixUniv___snd_bbd3c46ca1c9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:02:25.75843+00:00
-- url     : https://prove2.me/theorems/894e19eb-8dfa-513a-acd5-3b1d18eb9a80
-- title:
--   P2 M Global Theory Hom Fix Univ   snd bbd3c46ca1c9: P2 M Global Theory Hom Fix Univ   snd bbd3c46ca1c9
-- statement:
--   The P2 M Global Theory Hom Fix Univ   snd bbd3c46ca1c9 construction uses the P2 M Global Theory Hom Fix Univ   snd bbd3c46ca1c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordComp.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordComp.lean#L54-L55

import Mathlib
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
open GlobalTheory GlobalTheory.HomFixUniv
variable {A₀ B₀ X T : Scheme.{0}} {N : LB A₀} {H : LB B₀} {mA mB : ℕ}

theorem P2M_GlobalTheory_HomFixUniv___snd_bbd3c46ca1c9 {Rg : Type} [CommRing Rg] (A : Over (Sp Rg)) : θ A ≫ (snd (topS Rg) A).left = 𝟙 A.left := by sorry

alias «GlobalTheory».«HomFixUniv».«θ_snd» := P2M_GlobalTheory_HomFixUniv___snd_bbd3c46ca1c9
