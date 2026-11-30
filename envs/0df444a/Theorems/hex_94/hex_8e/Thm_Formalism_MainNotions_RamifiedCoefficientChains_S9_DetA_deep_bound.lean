-- Prove2me | Theorems.hex_94.hex_8e.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetA_deep_bound
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA.deep_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:14:40.854313+00:00
-- url     : https://prove2.me/theorems/948ee9fa-aa1b-5fce-8a78-961435806c7d
-- title:
--   Det A: deep bound
-- statement:
--   The Det A construction uses the deep bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsInLetterOfEvenIndex.lean#L62-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsInLetterOfEvenIndex.lean#L62-L100

import Mathlib
import Definitions.hex_11.hex_e1.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerUnitAndQFactor
import Definitions.hex_1e.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_GCoordProp
import Definitions.hex_29.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsInLetterOfEvenIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD Formalism.MainNotions.RamifiedCoefficientChains.S9.DetD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA.deep_bound (T : LocLat G Qp LL O) (τ : K →ₐ[Qp] LL) (bi S η : ℕ) (hηb : η < bi)
    (hwin : JumpsInV PD T.ρ τ (Set.Icc (-((bi + S : ℕ) : ℤ)) (-(bi : ℤ)) ∪ Set.Icc (-(η : ℤ)) η))
    (hnn : ∀ a, 0 ≤ multV PD T.ρ τ a)
    (hsum : ∑ a ∈ Finset.Icc (-((bi + S : ℕ) : ℤ)) (η : ℤ), multV PD T.ρ τ a = (finrank LL T.V : ℤ)) :
    ((bi + S : ℕ) : ℤ) * finrank LL T.V + ∑ a ∈ Finset.Icc (-((bi + S : ℕ) : ℤ)) (η : ℤ), a * multV PD T.ρ τ a
      - Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut.lowSum (PD := PD) T τ (bi + S) η ≤ (finrank LL T.V : ℤ) * S := by sorry
