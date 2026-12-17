-- Prove2me | Theorems.hex_cb.hex_07.Thm_GlobalTheory_HalfGeo_testSt_of_ptSt
-- name    : GlobalTheory.HalfGeo.testSt_of_ptSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:17:44.393217+00:00
-- url     : https://prove2.me/theorems/cb07af09-d59a-5eca-9722-19e2f7c938e2
-- title:
--   Half Geo: test St of pt St
-- statement:
--   The Half Geo construction uses the test St of pt St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestResultOfPoint.lean#L24-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestResultOfPoint.lean#L24-L86

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_50.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFramePrimeTangentCompat
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_4b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestResultOfPoint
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm
open GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LineNorm.Chart GlobalTheory.LieMet

theorem GlobalTheory.HalfGeo.testSt_of_ptSt : PtSt → TestSt := by sorry
