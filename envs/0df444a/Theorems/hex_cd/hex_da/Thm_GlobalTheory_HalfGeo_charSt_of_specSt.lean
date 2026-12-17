-- Prove2me | Theorems.hex_cd.hex_da.Thm_GlobalTheory_HalfGeo_charSt_of_specSt
-- name    : GlobalTheory.HalfGeo.charSt_of_specSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:08:32.225573+00:00
-- url     : https://prove2.me/theorems/cdda14a9-a68a-531d-836c-67cdbff1853d
-- title:
--   Half Geo: char St of spec St
-- statement:
--   The Half Geo construction uses the char St of spec St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterOfSpectralResult.lean#L44-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterOfSpectralResult.lean#L44-L98

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_eb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointExtensionSplit
import Definitions.hex_c3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionSectionPullback
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterOfSpectralResult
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
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HalfGeo
open GlobalTheory.HTMap GlobalTheory.HtChar

theorem GlobalTheory.HalfGeo.charSt_of_specSt : SpecSt → CharSt := by sorry
