-- Prove2me | Theorems.hex_da.hex_47.Thm_Formalism_MainNotions_N_Ln03_Pf_finalArc_holds
-- name    : Formalism.MainNotions.N.Ln03.Pf.finalArc_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:00:16.959007+00:00
-- url     : https://prove2.me/theorems/da4799bc-7864-5e42-9768-024574f3500b
-- title:
--   Pf: final Arc holds
-- statement:
--   The Pf construction uses the final Arc holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfAssemble.lean#L521-L603
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfAssemble.lean#L521-L603

import Definitions.hex_f8.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingStepsOf
import Definitions.hex_f8.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvDelta
import Definitions.hex_ad.hex_bf.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvGam
import Definitions.hex_51.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvLoc
import Definitions.hex_03.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvExp
import Definitions.hex_64.hex_58.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvFil
import Definitions.hex_47.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvRhoC
import Definitions.hex_41.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvEquiv
import Definitions.hex_33.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasis
import Definitions.hex_bd.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvJumps
import Definitions.hex_e5.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapLoc
import Definitions.hex_ba.hex_44.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapLocL
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapFl
import Definitions.hex_bf.hex_9d.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapHyp
import Definitions.hex_f1.hex_45.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_GaloisActionFrobeniusComm
import Definitions.hex_6b.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfKapUnit
import Definitions.hex_91.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLocReg
import Definitions.hex_72.hex_2b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMem
import Definitions.hex_26.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfHuZ
import Definitions.hex_fa.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfHOmega
import Definitions.hex_19.hex_39.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfJumpsLet
import Definitions.hex_8c.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_LvDataLocalizesConstOfCrystalline
import Definitions.hex_f1.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfSplit
import Definitions.hex_a5.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfCoeff
import Definitions.hex_2d.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfHOnil
import Definitions.hex_37.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordStepsOf
import Definitions.hex_77.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfAssemble
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}

theorem Formalism.MainNotions.N.Ln03.Pf.finalArc_holds [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [CharZero LL] [IsFractionRing O LL] [Fintype (K →ₐ[Qp] LL)]
    (Lb : LevB W) (uZ : ℤ_[PD.p]ˣ) (ιZ : ℤ_[PD.p] →+* O)
    {T₁ T₂ : LocLat G Qp LL O} {C₁ : Coord W (baseIdOf hR) T₁} {C₂ : Coord W (baseIdOf hR) T₂}
    {F : LatHom T₁.L T₂.L} (hC : CoordHom C₁ C₂ F) (c : ZMod n) (ell : ℕ) (H : ℕ → ℕ) (ϖ : O)
    (j M g G₀ Sz η : ℕ) (ty : ZMod n → LT) {r₁ r₂ : ℕ} (e₁ : Fin r₁ → C₁.V) (e₂ : Fin r₂ → C₂.V)
    (P : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O))

    (levN_eq : ∀ (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL) (x : ↥(W.N T)) (k : ℤ),
      W.levN T i ζ x k = ιV PD (LL := LL) (V := T.V) (Lb.levB T i ζ x k))
    (cmp_eq : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (i : ZMod n) (x : ↥(W.N T)),
      W.cmp T ((letE i : LetA O n) • x) = Lb.levB T i 1 x 0)
    (levB_φ : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (i : ZMod n) (ζ : LL),
      (∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) → ∀ (x : ↥(W.N T)) (m : ℕ)
      (hx : W.Q ^ m • W.φD T (x : W.DD T) ∈ W.N T) (k : ℤ),
      Lb.levB T i ζ ⟨W.Q ^ m • W.φD T (x : W.DD T), hx⟩ k =
        ∑ᶠ j : ℕ, PowerSeries.coeff j (W.lev i ζ (W.Q ^ m)) •
          (((PD.p : LL) ^ (k - (j : ℤ))) •
            φVB PD (LL := LL) (V := T.V) (Lb.levB T (i - 1) (ζ ^ PD.p) x (k - (j : ℤ)))))
    (levB_Γ : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (g : W.Gam) (i : ZMod n) (ζ ζ' : LL) (j a : ℕ),
      IsPrimitiveRoot ζ (PD.p ^ j) → (j : WithTop ℚ) ≤ v (algebraMap O LL (W.χΓ g : O) - (a : LL)) →
      ζ' = ζ ^ a → ∀ (x : ↥(W.N T)) (hx : W.γD T g (x : W.DD T) ∈ W.N T) (k : ℤ),
      Lb.levB T i ζ ⟨W.γD T g (x : W.DD T), hx⟩ k = (algebraMap O LL (W.χΓ g : O)) ^ k • Lb.levB T i ζ' x k)
    (lev_Γ : ∀ (g : W.Gam) (i : ZMod n) (ζ ζ' : LL) (j a : ℕ),
      IsPrimitiveRoot ζ (PD.p ^ j) → (j : WithTop ℚ) ≤ v (algebraMap O LL (W.χΓ g : O) - (a : LL)) →
      ζ' = ζ ^ a → ∀ f : LetA O n,
      W.lev i ζ (W.γA g f) = PowerSeries.rescale (algebraMap O LL (W.χΓ g : O)) (W.lev i ζ' f))
    (lev_φ : ∀ (i : ZMod n) (ζ : LL), (∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) → ∀ f : LetA O n,
      W.lev i ζ (W.φA f) = PowerSeries.rescale (PD.p : LL) (W.lev (i - 1) (ζ ^ PD.p) f))

    (hs1 : W.s = 1) {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} (hP4 : Formalism.MainNotions.DeltaInvariantLattices.P4W W Pt)
    (hP4L : LevelMapHodgeFiltration W) (hSat : Sat W) (hP3 : Formalism.MainNotions.DeltaInvariantLattices.P3W W) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hP5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (hDR : Formalism.MainNotions.TruncatedSeriesCountingBounds.DdREqDcris PD LL)
    (hQuot : ∀ (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L), CrysLat PD T₁ → CrysLat PD T₂ → F.Onto →
      ∀ (τ : K →ₐ[Qp] LL) (a : ℤ), IsJumpV PD T₂.ρ τ a → IsJumpV PD T₁.ρ τ a)

    (hc₁ : CrysLat PD T₁) (hc₂ : CrysLat PD T₂) (hon : F.Onto) (hJ : KindJumps PD T₁ W.emb G₀ Sz η ty)

    (valRing : ValRing O v) (hKb : Function.Bijective (algebraMap K₀ K))

    (hϖ : Irreducible ϖ) (hℓm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
    (hn : ell ≤ n) (hroot : ∃ ζ : LL, IsPrimitiveRoot ζ (PD.p ^ n))
    (G2 : ∃ w : (PowerSeries O)ˣ, (baseIdOf hR).ι (baseIdOf hR).Bs.q = (w : PowerSeries O) *
      (((Polynomial.cyclotomic PD.p O).comp (Polynomial.X + 1) : Polynomial O) : PowerSeries O))
    (hφ : W.φ₀ PowerSeries.X = (1 + PowerSeries.X) ^ PD.p - 1)
    (hρζ : ∀ s < ell, ∀ ζ ∈ primitiveRoots (PD.p ^ (s + 1)) LL,
      1 + rhoZ W c ζ PowerSeries.X = PowerSeries.C ζ * PowerSeries.exp LL)
    (huZv : ((uZ : ℤ_[PD.p]) - 1).valuation = 1) (hutie : ιZ uZ = (W.χΓ W.gam : O))
    (hom' : ∀ a : ZMod PD.p, a ≠ 0 → ∃ j : DeltaT PD.p, PadicInt.toZMod (j.1 : ℤ_[PD.p]) = a)

    (hl : 5 ≤ PD.p)
    (hBasis₁ : Module.Basis (Fin r₁) (PowerSeries O) ↥((latOf C₁).N (c - (ell : ZMod n))))
    (hBasis_e₁ : ∀ k, (hBasis₁ k : C₁.V) = e₁ k)
    (hBasis₂ : Module.Basis (Fin r₂) (PowerSeries O) ↥((latOf C₂).N (c - (ell : ZMod n))))
    (hBasis_e₂ : ∀ k, (hBasis₂ k : C₂.V) = e₂ k)
    (hP : ∀ k, ∃ a : Fin r₂ → PowerSeries O, (latHomOf hC).f (e₁ k) = ∑ l, a l • e₂ l ∧
      ∀ l, LinearMap.toMatrix' P l k = PowerSeries.constantCoeff (a l))
    (hj : j ≤ ell) (h3g : 3 * g ≤ ((baseIdOf hR).Bs.ℓ - 1) * M) :
    E.FinalArc (latHomOf hC) c ell H LL (KsW W) (DeltaT PD.p) ϖ (W.χΓ W.gam) j M g G₀ Sz η
      (E.kindAt (kdOf ty) c) (E.sizeAt (bbOf ty) c) := by sorry
