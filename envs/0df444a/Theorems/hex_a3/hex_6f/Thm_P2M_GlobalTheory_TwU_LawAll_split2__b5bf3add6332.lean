-- Prove2me | Theorems.hex_a3.hex_6f.Thm_P2M_GlobalTheory_TwU_LawAll_split2__b5bf3add6332
-- name    : P2M_GlobalTheory_TwU_LawAll_split2__b5bf3add6332
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:42:32.680482+00:00
-- url     : https://prove2.me/theorems/a36f5819-8f55-5103-9338-b7f28ed51f66
-- title:
--   P2 M Global Theory Tw U Law All split2  b5bf3add6332: P2 M Global Theory Tw U Law All split2  b5bf3add6332
-- statement:
--   The P2 M Global Theory Tw U Law All split2  b5bf3add6332 construction uses the P2 M Global Theory Tw U Law All split2  b5bf3add6332 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L495-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L495-L507

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {D : D7}
variable (X : Sys p) (E : CEmb X.G) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
  (fd : FData X D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (cS : ℂ_[p])
  (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v)

theorem P2M_GlobalTheory_TwU_LawAll_split2__b5bf3add6332 (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) (hFr : ∀ v, IsUnit (fd.frM j La v).det)
    (g : MvPowerSeries (X.ZA j) ℂ_[p]) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    linSub (fun x y => cS * subBG E pos fd j La La' (kapOf X pos j x) (kapOf X pos j y)) g =
      SA X ℂ_[p] j (frameInv fd j La) (linSub (vMat ℂ_[p] fd cS j La') g) := by sorry

alias «GlobalTheory».«TwU».«LawAll».«split2'» := P2M_GlobalTheory_TwU_LawAll_split2__b5bf3add6332
