-- Prove2me | Theorems.hex_84.hex_06.Thm_GlobalTheory_ArcCM_SplitLat_perFr_neg
-- name    : GlobalTheory.ArcCM.SplitLat.perFr_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:26:37.261354+00:00
-- url     : https://prove2.me/theorems/8406f865-1785-5bd3-b10c-08c989f516eb
-- title:
--   Split Lat: per Fr neg
-- statement:
--   The Split Lat construction uses the per Fr neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsCmLatticeDataAbelianPartSplitPoint.lean#L156-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsCmLatticeDataAbelianPartSplitPoint.lean#L156-L182

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_28.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TraceMulConjIntIffMemOfMulDifferentEqOne
import Definitions.hex_67.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FinrankInt
import Definitions.hex_a8.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChange
import Definitions.hex_b1.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicIndexSums
import Definitions.hex_6d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmLatticeDataAbelianPartSplitPoint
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
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.SplitLat
open GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ArcCM.SplitLat.perFr_neg (X : Data E r) (h0 : 0 < X.p0) (ξ : Fin r → E) {x : Frame X.Ψ r} (hx : x ∈ X.dom) (v : Fin r → E)
    (hv : X.Jz x (X.ucomp x ξ (X.embV v)) = -(Complex.I • X.ucomp x ξ (X.embV v))) (a : E) {τ : E →+* ℂ}
    (hτ : τ ∉ X.Ψ) : ∃ c : ℂ, ∀ i, perFr X x (a • v) τ i = c * perFr X x ξ τ i := by sorry
