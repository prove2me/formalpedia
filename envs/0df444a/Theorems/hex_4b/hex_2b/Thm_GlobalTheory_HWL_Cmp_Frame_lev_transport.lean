-- Prove2me | Theorems.hex_4b.hex_2b.Thm_GlobalTheory_HWL_Cmp_Frame_lev_transport
-- name    : GlobalTheory.HWL.Cmp.Frame.lev_transport
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:44:49.24714+00:00
-- url     : https://prove2.me/theorems/4b2b7338-fe86-5091-bfb4-bc9fa828f3b5
-- title:
--   Frame: lev transport
-- statement:
--   The Frame construction uses the lev transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinsumCoeffOne.lean#L241-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinsumCoeffOne.lean#L241-L276

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_5d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesTransport
import Definitions.hex_b4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCoeffOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Matrix
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s}
variable {R : WSer Γ} {b₀ : LetA O n →+* LL ⊗[Qp] B} {tS zS : BdR}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {I : WIo R (O ⊗[Zl] Ai) RW inclR φR gR πA} {E : WEt I} {zl : PowerSeries Zl →+* LetA O n}
open GlobalTheory.HWL.Cmp.Frame
variable {Dc : Disc R b₀ tS zS} {Mo : WN E zl} {T T' : LocLat G Qp LL O}
variable (bT : ∀ T : LocLat G Qp LL O, ↥(Mo.N T) →+ T.V ⊗[Qp] B)

theorem GlobalTheory.HWL.Cmp.Frame.lev_transport (F : Frame Dc Mo T) (F' : Frame Dc Mo T') (σ : LetA LL n →+* LetA LL n)
    (hσ : ∀ a ∈ Dc.C, σ a ∈ Dc.C) (i i₀ : ZMod n) (ζ ζ₀ κ : LL) (hκ : κ ≠ 0)
    (hex : ∀ f, Dc.ex i ζ (Dc.res σ hσ f) = PowerSeries.rescale κ (Dc.ex i₀ ζ₀ f)) (q q' : LetA O n)
    (hq : ∀ a, toL O LL n q * a = 0 → a = 0) (H : Matrix (Fin F'.r) (Fin F.r) (LetA O n))
    (Cm : Matrix (Fin F'.r) (Fin F.r) (ZMod n → LL))
    (hU : H.map (toL O LL n) * F.U.map σ = toL O LL n q • (F'.U * Cm.map cst))
    (σA : LetA O n →+* LetA O n) (hσA : ∀ a, toL O LL n (σA a) = σ (toL O LL n a))
    (x : ↥(Mo.N T)) (y : ↥(Mo.N T'))
    (hxy : q • y = q' • ∑ p, σA (F.nb.repr x p) • ∑ j, H j p • F'.nb j)
    (h : T.V ⊗[Qp] B →ₗ[LL] T'.V ⊗[Qp] B) (hD : ∀ p, h (F.Dl bT i₀ p) = ∑ j, Cm j p i • F'.Dl bT i j) (k : ℤ) :
    F'.lev bT i ζ y k = ∑ᶠ j : ℕ, PowerSeries.coeff j (R.lev i ζ q') •
      (κ ^ (k - (j : ℤ)) • h (F.lev bT i₀ ζ₀ x (k - (j : ℤ)))) := by sorry
