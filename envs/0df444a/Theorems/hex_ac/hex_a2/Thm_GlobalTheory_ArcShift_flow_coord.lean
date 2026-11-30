-- Prove2me | Theorems.hex_ac.hex_a2.Thm_GlobalTheory_ArcShift_flow_coord
-- name    : GlobalTheory.ArcShift.flow_coord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:10.647135+00:00
-- url     : https://prove2.me/theorems/aca2346b-1670-5d36-92f2-2eebb58d47e9
-- title:
--   Arc Shift: flow coord
-- statement:
--   The Arc Shift construction uses the flow coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNormAnOnOrbit.lean#L239-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNormAnOnOrbit.lean#L239-L267

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_4e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcEqFlowOrbit
import Definitions.hex_6b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorant
import Definitions.hex_54.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CmFieldHostElementAddConjEqOne
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNormAnOnOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
noncomputable section
open GlobalTheory GlobalTheory.ArcShift
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r} (Uw : UnfWit U)

theorem GlobalTheory.ArcShift.flow_coord (hσ : GoodEmb c σ) (hU : IsUnf U) (k : U.Comp) (ξ' : Fin r → E) (hξ' : herm (U.X k).Gm ξ' ξ' = 0)
    (x : (U.X k).dom) :
    ∃ (tau : Fin Uw.g → (U.X k).Ψ) (W : (Uw.F.Di (Uw.ik k)).La → Fin Uw.g → ℂ),
      (∀ s hs v j, Uw.Pm k ⟨(U.X k).flow ξ' s x.1, hs⟩ v j = Uw.Pm k x v j - s (tau j) * W v j) ∧
      ∀ sE : E, cc sE = sE → ∀ v u, (Uw.φ k u : Fin r → E) =
        (-(sE * (U.X k).κ0 * herm (U.X k).Gm (Uw.φ k v : Fin r → E) ξ')) • ξ' →
        ∀ j, Uw.Pm k x u j = -((tau j).1 sE * W v j) := by sorry
