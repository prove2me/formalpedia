-- Prove2me | Theorems.hex_bc.hex_89.Thm_GlobalTheory_T_closed_point_below_algebraic
-- name    : GlobalTheory.T.closed_point_below_algebraic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:27:01.938477+00:00
-- url     : https://prove2.me/theorems/bc893717-d8f0-54a9-bff4-3e789a98595d
-- title:
--   T: closed point below algebraic
-- statement:
--   The T construction uses the closed point below algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointBelowAlgebraicStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointBelowAlgebraicStatement.lean#L9-L10

import Mathlib
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraic
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.closed_point_below_algebraic : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (p : Sp Qb ⟶ Y.X), IsClosed ({below p} : Set Y.X) := by sorry
