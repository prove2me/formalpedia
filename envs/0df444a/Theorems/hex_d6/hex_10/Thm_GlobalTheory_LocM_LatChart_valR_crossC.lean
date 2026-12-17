-- Prove2me | Theorems.hex_d6.hex_10.Thm_GlobalTheory_LocM_LatChart_valR_crossC
-- name    : GlobalTheory.LocM.LatChart.valR_crossC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:39:03.672203+00:00
-- url     : https://prove2.me/theorems/d610f695-909f-5823-8fb0-f8a5ee26f097
-- title:
--   Lat Chart: val R cross C
-- statement:
--   The Lat Chart construction uses the val R cross C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDiagAtOfFlagAt.lean#L75-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDiagAtOfFlagAt.lean#L75-L124

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_d9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMapUnique
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Definitions.hex_1a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransitionUniqueAndPoints
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulEqOneOfSubst
import Definitions.hex_9d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagAtOfFlagAt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.GradedPieces GlobalTheory.Points GlobalTheory.LieMet
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.LatChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z B : Mdl Y i₀} {L : Lat B}

theorem GlobalTheory.LocM.LatChart.valR_crossC (q q' : LatChart Z L) (hg : q.g = q'.g) {k : Type} [Field k] {x : Sp k ⟶ Z.X}
    {u u' : Vecs Dw (Y Z.i).t k} (hu : q.FrameAt x u) (hu' : q'.FrameAt x u') (σ : E →+* ℂ) (i : Fin (Dw.mult σ))
    (cf : Fin (Dw.mult σ) → k) (hc : IsCombAtG (Y Z.i).t (x ≫ Z.π) (u' σ) cf (u σ i)) (l : Fin q'.n) :
    valR x (q.U ⊓ q'.U) (crossC q q' hg σ i l) = ∑ b, cf b * valR x q'.U (q'.c σ b l) := by sorry
