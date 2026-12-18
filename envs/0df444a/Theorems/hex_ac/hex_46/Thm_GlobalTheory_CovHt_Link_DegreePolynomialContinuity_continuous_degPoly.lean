-- Prove2me | Theorems.hex_ac.hex_46.Thm_GlobalTheory_CovHt_Link_DegreePolynomialContinuity_continuous_degPoly
-- name    : GlobalTheory.CovHt.Link.DegreePolynomialContinuity.continuous_degPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:25:43.641686+00:00
-- url     : https://prove2.me/theorems/ac46663a-66ae-5eae-a515-cebe173a5725
-- title:
--   Degree Polynomial Continuity: continuous deg Poly
-- statement:
--   The Degree Polynomial Continuity construction uses the continuous deg Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean#L83-L85

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_81.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarDegreeTendstoIntersection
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

theorem GlobalTheory.CovHt.Link.DegreePolynomialContinuity.continuous_degPoly (L b : Y.Dv) : Continuous (degPoly Y L b) := by sorry
