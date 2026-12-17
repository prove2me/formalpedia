-- Prove2me | Theorems.hex_52.hex_64.Thm_GlobalTheory_Mean4O_isClosed_below_algebraic
-- name    : GlobalTheory.Mean4O.isClosed_below_algebraic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:22:36.367641+00:00
-- url     : https://prove2.me/theorems/52642e0f-f08d-53ab-b243-81f1b0e74728
-- title:
--   Mean4 O: is Closed below algebraic
-- statement:
--   The Mean4 O construction uses the is Closed below algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointBelowAlgebraic.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointBelowAlgebraic.lean#L26-L36

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraic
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.isClosed_below_algebraic (F : Type) [Field F] [NumberField F] (Y : Var F)
    (p : Sp Qb ⟶ Y.X) : IsClosed ({below p} : Set Y.X) := by sorry
