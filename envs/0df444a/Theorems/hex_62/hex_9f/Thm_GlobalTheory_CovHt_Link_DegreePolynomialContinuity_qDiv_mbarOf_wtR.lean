-- Prove2me | Theorems.hex_62.hex_9f.Thm_GlobalTheory_CovHt_Link_DegreePolynomialContinuity_qDiv_mbarOf_wtR
-- name    : GlobalTheory.CovHt.Link.DegreePolynomialContinuity.qDiv_mbarOf_wtR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:30:30.439955+00:00
-- url     : https://prove2.me/theorems/629f29b1-aa3a-5af8-ad09-32e6a8aab307
-- title:
--   Degree Polynomial Continuity: q Div mbar Of wt R
-- statement:
--   The Degree Polynomial Continuity construction uses the q Div mbar Of wt R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean#L185-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarDegreeTendstoIntersection.lean#L185-L190

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_81.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarDegreeTendstoIntersection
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
variable {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j)
variable {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag) (k : s.Comp)

theorem GlobalTheory.CovHt.Link.DegreePolynomialContinuity.qDiv_mbarOf_wtR {x : ToroidalCompactificationData s} (P : Mean4O.PolOf x Φ) (B : ℝ) (L : CmList A) (u : AllWt.Weight S.Dw)
    {r : ℚ} (hr : 0 < r) :
    qDiv (mbarOf P B (wtR L u) r k) = (1 : ℚ) ⊗ₜ[ℤ] (Φ.C k).Lw u - r ⊗ₜ[ℤ] P.bd k := by sorry
