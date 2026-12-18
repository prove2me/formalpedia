-- Prove2me | Theorems.hex_a1.hex_9c.Thm_GlobalTheory_CovHt_Link_DegreePolynomialContinuity_tendsto_deg
-- name    : GlobalTheory.CovHt.Link.DegreePolynomialContinuity.tendsto_deg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:36:18.997293+00:00
-- url     : https://prove2.me/theorems/a19c2481-b106-5e7d-b0e5-b9612bf18303
-- title:
--   Degree Polynomial Continuity: tendsto deg
-- statement:
--   The Degree Polynomial Continuity construction uses the tendsto deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean#L107-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean#L107-L116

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

theorem GlobalTheory.CovHt.Link.DegreePolynomialContinuity.tendsto_deg (f : ℚ → Adl C Y) (L b : Y.Dv)
    (h : ∀ r : ℚ, 0 < r → qDiv (f r) = (1 : ℚ) ⊗ₜ[ℤ] L - r ⊗ₜ[ℤ] b) :
    Tendsto (fun r => (f r).deg) (𝓝[>] 0) (𝓝 (Y.inter fun _ => L : ℝ)) := by sorry
