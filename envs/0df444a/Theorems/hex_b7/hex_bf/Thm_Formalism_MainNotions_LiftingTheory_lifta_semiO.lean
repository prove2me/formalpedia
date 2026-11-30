-- Prove2me | Theorems.hex_b7.hex_bf.Thm_Formalism_MainNotions_LiftingTheory_lifta_semiO
-- name    : Formalism.MainNotions.LiftingTheory.lifta_semiO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:19:35.879672+00:00
-- url     : https://prove2.me/theorems/b7bf7343-b2a1-4d2d-bcfa-113258a8a542
-- title:
--   Lifting Theory: lifta semi O
-- statement:
--   The Lifting Theory construction uses the lifta semi O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L1005-L1027
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L1005-L1027

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.LiftingTheory.lifta_semiO (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (c : W.EE)
    (hc : algebraMap (LetA O n) W.EE W.π₀ * c = 1) (hA : CaseA W) (hD : coreDss W)
    (Mi hi : ZMod n → ℕ) (hT : IsCrys PD T.ρ) (hJ : JumpsLet W T Mi hi) (cO : ℤ → O)
    (hcO : ∀ x : ℤ, ((PD.p : ℕ) : O) * cO x = 1 - (((W.χΓ W.gam) ^ (-x) : Oˣ) : O)) (Y : ℕ)
    (y : W.DD T) (hy : qp W ^ Y • y ∈ W.N T) (hyΔ : ∀ δ ∈ W.DelF, W.γD T δ y = y) :
    Polynomial.aeval (lifta_δ W T c)
      (∏ x ∈ ((jumpSet W T (Mmax n Mi) (Mmax n hi)) ×ˢ Finset.Icc (1 : ℤ) Y).image
        (fun p : ℤ × ℤ => p.1 + p.2), (Polynomial.X - Polynomial.C (cO x) : Polynomial O)) y ∈
      W.N T := by sorry
