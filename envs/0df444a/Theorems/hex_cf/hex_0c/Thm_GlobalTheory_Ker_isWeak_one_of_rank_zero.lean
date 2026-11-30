-- Prove2me | Theorems.hex_cf.hex_0c.Thm_GlobalTheory_Ker_isWeak_one_of_rank_zero
-- name    : GlobalTheory.Ker.isWeak_one_of_rank_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:17:32.155191+00:00
-- url     : https://prove2.me/theorems/cf0c2362-11d1-5a6e-88b5-311be201d583
-- title:
--   Ker: is Weak one of rank zero
-- statement:
--   The Ker construction uses the is Weak one of rank zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IsWeakOneOfRankZero.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IsWeakOneOfRankZero.lean#L15-L25

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsWeakOneOfRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker

theorem GlobalTheory.Ker.isWeak_one_of_rank_zero (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (h : T.rank = 0) :
    IsWeak ψ S T 1 := by sorry
