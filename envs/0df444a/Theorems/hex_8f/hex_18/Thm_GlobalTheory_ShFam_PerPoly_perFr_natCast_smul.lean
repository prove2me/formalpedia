-- Prove2me | Theorems.hex_8f.hex_18.Thm_GlobalTheory_ShFam_PerPoly_perFr_natCast_smul
-- name    : GlobalTheory.ShFam.PerPoly.perFr_natCast_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:04:38.922484+00:00
-- url     : https://prove2.me/theorems/8f1883a7-568b-5b02-a0d3-f0d2d6ba06cd
-- title:
--   Per Poly: per Fr nat Cast smul
-- statement:
--   The Per Poly construction uses the per Fr nat Cast smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenframeSpecializationUniformBound.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenframeSpecializationUniformBound.lean#L19-L24

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_97.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsPolynomialGrowthLatticeVectorArcStatement
import Definitions.hex_25.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsBoundedOutsideCmTypeOfDefiniteArcLiftStatement
import Definitions.hex_b8.hex_5e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTerFurther
import Definitions.hex_c0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenframeSpecializationUniformBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PerPoly
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.ShFam.PerPoly.perFr_natCast_smul {N : ℕ} (X : Data E N) (x : Frame X.Ψ N) (v : Fin N → E) (n : ℕ) (τ : E →+* ℂ) (i : ℕ) :
    perFr X x ((n : E) • v) τ i = (n : ℂ) * perFr X x v τ i := by sorry
