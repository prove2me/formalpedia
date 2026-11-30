-- Prove2me | Theorems.hex_bb.hex_b6.Thm_Formalism_MainNotions_N_Ln03_Pf_lambda_of_matrixCongruences
-- name    : Formalism.MainNotions.N.Ln03.Pf.lambda_of_matrixCongruences
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:06:13.760915+00:00
-- url     : https://prove2.me/theorems/bbb6d798-037c-54a2-8148-8c9e7d58a02f
-- title:
--   Pf: lambda of matrix Congruences
-- statement:
--   The Pf construction uses the lambda of matrix Congruences property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/GaloisActionFrobeniusComm.lean#L125-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/GaloisActionFrobeniusComm.lean#L125-L183

import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapFl
import Definitions.hex_f1.hex_45.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_GaloisActionFrobeniusComm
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {hR : Ring9 W}
variable {T₁ T₂ : LocLat G Qp LL O} {C₁ : Coord W (baseIdOf hR) T₁} {C₂ : Coord W (baseIdOf hR) T₂}
  {F : LatHom T₁.L T₂.L} {c : ZMod n} {ell : ℕ} {r₁ r₂ : ℕ}

theorem Formalism.MainNotions.N.Ln03.Pf.lambda_of_matrixCongruences (hC : CoordHom C₁ C₂ F) (hD : MemD W F c) (e₁ : Fin r₁ → C₁.V)
    (e₂ : Fin r₂ → C₂.V) (P : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O))
    (he₁ : ∀ k, e₁ k ∈ (latOf C₁).N (c - (ell : ZMod n)))
    (he₂ : ∀ l, e₂ l ∈ (latOf C₂).N (c - (ell : ZMod n)))
    (prLIs : ∀ k, (latHomOf hC).f (e₁ k) -
        ∑ l, PowerSeries.C (LinearMap.toMatrix' P l k) • e₂ l ∈
      E.sm (PowerSeries.X : PowerSeries O) ((latOf C₂).N (c - (ell : ZMod n)))) :
    ∀ k, dmapOf hD (lamOf C₁ c ell e₁ k) =
      ∑ l, algebraMap O LL (LinearMap.toMatrix' P l k) • lamOf C₂ c ell e₂ l := by sorry
