-- Prove2me | Theorems.hex_bf.hex_91.Thm_GlobalTheory_CovHt_Link_DegreePolynomialContinuity_deg_eq_degPoly
-- name    : GlobalTheory.CovHt.Link.DegreePolynomialContinuity.deg_eq_degPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:12.094843+00:00
-- url     : https://prove2.me/theorems/bf91b9fd-4714-5134-b09e-2e77901baa6c
-- title:
--   Degree Polynomial Continuity: deg eq deg Poly
-- statement:
--   The Degree Polynomial Continuity construction uses the deg eq deg Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean#L58-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean#L58-L81

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_81.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarDegreeTendstoIntersection
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.DegreePolynomialContinuity
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {C : CxSt F}

theorem GlobalTheory.CovHt.Link.DegreePolynomialContinuity.deg_eq_degPoly (A : Adl C Y) (L b : Y.Dv) {M a e : ℤ} (hM0 : 0 < M) (ha : 0 < a)
    (han : (a : ℚ) = M * ((A.n : ℕ) : ℚ)) (hM : M • A.D = a • L + e • b) :
    A.deg = degPoly Y L b ((e : ℝ) / a) := by sorry
