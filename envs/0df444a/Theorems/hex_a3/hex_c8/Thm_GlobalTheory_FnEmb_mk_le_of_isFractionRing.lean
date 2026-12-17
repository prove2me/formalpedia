-- Prove2me | Theorems.hex_a3.hex_c8.Thm_GlobalTheory_FnEmb_mk_le_of_isFractionRing
-- name    : GlobalTheory.FnEmb.mk_le_of_isFractionRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:58:00.449712+00:00
-- url     : https://prove2.me/theorems/a3c8e7fe-3d53-55ff-b778-9b2602bedc1d
-- title:
--   Fn Emb: mk le of is Fraction Ring
-- statement:
--   The Fn Emb construction uses the mk le of is Fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticVarietyEmbedsComplex.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticVarietyEmbedsComplex.lean#L13-L16

import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyEmbedsComplex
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Cardinal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory GlobalTheory.FnEmb

theorem GlobalTheory.FnEmb.mk_le_of_isFractionRing (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] :
    #K ≤ max #A ℵ₀ := by sorry
