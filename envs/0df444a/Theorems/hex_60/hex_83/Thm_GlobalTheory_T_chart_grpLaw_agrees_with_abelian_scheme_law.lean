-- Prove2me | Theorems.hex_60.hex_83.Thm_GlobalTheory_T_chart_grpLaw_agrees_with_abelian_scheme_law
-- name    : GlobalTheory.T.chart_grpLaw_agrees_with_abelian_scheme_law
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:35:11.393139+00:00
-- url     : https://prove2.me/theorems/6083b707-6b63-52ca-a34a-c14a1608c84e
-- title:
--   T: chart grp Law agrees with abelian scheme law
-- statement:
--   The T construction uses the chart grp Law agrees with abelian scheme law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartGrpLawAgreesWithAbelianSchemeLawStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartGrpLawAgreesWithAbelianSchemeLawStatement.lean#L10-L11

import Mathlib
import Definitions.hex_41.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartGrpLawAgreesWithAbelianSchemeLaw
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_63.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartGrpLawAgreesWithAbelianSchemeLawStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chart_grpLaw_agrees_with_abelian_scheme_law : ∀ (σ : Setup) (E : Emb σ) (x : Sp σ.R), MulAgree (σ.C x).G σ.A (E.emb x) E.ιA := by sorry
