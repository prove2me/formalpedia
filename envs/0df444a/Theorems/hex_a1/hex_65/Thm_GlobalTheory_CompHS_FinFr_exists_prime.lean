-- Prove2me | Theorems.hex_a1.hex_65.Thm_GlobalTheory_CompHS_FinFr_exists_prime
-- name    : GlobalTheory.CompHS.FinFr.exists_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:19:17.411747+00:00
-- url     : https://prove2.me/theorems/a1654505-5d40-5ce9-aea0-cd7f464df1da
-- title:
--   Fin Fr: exists prime
-- statement:
--   The Fin Fr construction uses the exists prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WedgeNrmLeOfWedgeNormLe.lean#L339-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WedgeNrmLeOfWedgeNormLe.lean#L339-L352

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameAfterExtIffAnd
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModuliPointIntegralFrameAfterFiniteExtension
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFrameExtensionOfRankZeroSignature
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Theorems.hex_6b.hex_90.Thm_GlobalTheory_Ex_OneGen_exists_prime
import Theorems.hex_ca.hex_ae.Thm_GlobalTheory_SS_MaxUnr_exists_prime
import Theorems.hex_d6.hex_b5.Thm_GlobalTheory_SpecialAmple_exists_prime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open NumberField IsDedekindDomain TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.AllWt GlobalTheory.FlagTan
open scoped ENNReal Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {K : Type} [Field K] [NumberField K]
variable [Algebra c.F K] {y : FrPt Xo c K} {v : FinitePlace K} (F : FinFr y v)
open GlobalTheory.CompHS.FinFr

theorem GlobalTheory.CompHS.FinFr.exists_prime : ∃ p : ℕ, p.Prime ∧ (p : F.T.V) ∈ IsLocalRing.maximalIdeal F.T.V ∧
    ∀ q : ℕ, q.Prime → q ≠ p → v (q : K) = 1 := by sorry
