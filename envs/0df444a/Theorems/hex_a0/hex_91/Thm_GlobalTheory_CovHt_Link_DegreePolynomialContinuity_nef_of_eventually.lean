-- Prove2me | Theorems.hex_a0.hex_91.Thm_GlobalTheory_CovHt_Link_DegreePolynomialContinuity_nef_of_eventually
-- name    : GlobalTheory.CovHt.Link.DegreePolynomialContinuity.nef_of_eventually
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:04.809794+00:00
-- url     : https://prove2.me/theorems/a091a9b1-e8dc-5d29-a4c0-9c24029e241f
-- title:
--   Degree Polynomial Continuity: nef of eventually
-- statement:
--   The Degree Polynomial Continuity construction uses the nef of eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean#L118-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean#L118-L139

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

theorem GlobalTheory.CovHt.Link.DegreePolynomialContinuity.nef_of_eventually (f : ℚ → Adl C Y) (L b : Y.Dv)
    (h : ∀ r : ℚ, 0 < r → qDiv (f r) = (1 : ℚ) ⊗ₜ[ℤ] L - r ⊗ₜ[ℤ] b)
    (hn : ∀ᶠ r : ℚ in 𝓝[>] 0, Y.nef (f r).D) : Y.nef L := by sorry
