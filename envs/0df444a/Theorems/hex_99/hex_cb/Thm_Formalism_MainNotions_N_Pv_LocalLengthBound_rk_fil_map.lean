-- Prove2me | Theorems.hex_99.hex_cb.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_fil_map
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.rk_fil_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:33:17.543845+00:00
-- url     : https://prove2.me/theorems/99cbf7bb-3c72-5d3a-8c34-dcd365898e80
-- title:
--   Local Length Bound: rk fil map
-- statement:
--   The Local Length Bound construction uses the rk fil map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkFilLetter.lean#L25-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkFilLetter.lean#L25-L51

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_c2.hex_3d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkDcrisLSumZero
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.rk_fil_map (hK : Function.Bijective (algebraMap K₀ K)) (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL)
    (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (h1 : IsCrys PD T₁.ρ) (h2 : IsCrys PD T₂.ρ) (hon : F.Onto) (a : ℤ) :
    (FilCris PD T₁.ρ a).map (Formalism.MainNotions.RamifiedCoefficientChains.mapVB (B := B) LL F.f) = FilCris PD T₂.ρ a ∧
      (Dcris PD T₁.ρ).map (Formalism.MainNotions.RamifiedCoefficientChains.mapVB (B := B) LL F.f) = Dcris PD T₂.ρ := by sorry
