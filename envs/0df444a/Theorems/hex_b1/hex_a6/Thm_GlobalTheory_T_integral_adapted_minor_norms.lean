-- Prove2me | Theorems.hex_b1.hex_a6.Thm_GlobalTheory_T_integral_adapted_minor_norms
-- name    : GlobalTheory.T.integral_adapted_minor_norms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:18:45.18337+00:00
-- url     : https://prove2.me/theorems/b1a68218-89a8-59f9-b5e6-e544800142b6
-- title:
--   T: integral adapted minor norms
-- statement:
--   The T construction uses the integral adapted minor norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdaptedMinorNormsStatement.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdaptedMinorNormsStatement.lean#L14-L17

import Mathlib
import Definitions.hex_d3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdaptedMinorNorms
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_94.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdaptedMinorNormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_adapted_minor_norms : ∀ {K : Type} [NormedField K] [IsUltrametricDist K] {κ : Type} [Fintype κ] (bl : κ → ℕ) {g : ℕ}
    (P : Matrix (Fin g) κ K), IntAdapted bl P →
    (∀ (w : κ ≃ Fin g) (k : ℕ), ‖minor bl w k P‖ ≤ 1) ∧ ∃ w : κ ≃ Fin g, ∀ k : ℕ, ‖minor bl w k P‖ = 1 := by sorry
