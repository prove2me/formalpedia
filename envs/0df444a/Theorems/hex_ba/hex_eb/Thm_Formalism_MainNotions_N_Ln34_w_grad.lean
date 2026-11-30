-- Prove2me | Theorems.hex_ba.hex_eb.Thm_Formalism_MainNotions_N_Ln34_w_grad
-- name    : Formalism.MainNotions.N.Ln34.w_grad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:00:58.510573+00:00
-- url     : https://prove2.me/theorems/baebfc72-b8c7-5e0a-b336-db4fb9cd7f0b
-- title:
--   Ln34: w grad
-- statement:
--   The Ln34 construction uses the w grad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/WLocal.lean#L160-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/WLocal.lean#L160-L174

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_d8.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_WLocal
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.N.Ln34.w_grad (T : LocLat G Qp LL O) (π' f : LetA O n) (c₀ : O) (hf : W.γA W.gam π' = π' * f)
    (htf : ∀ i : ℕ, ∃ ti ∈ W.AΔ, f ^ i = algebraMap O (LetA O n) c₀ ^ i + π' * ti)
    (X : Submodule O (W.DD T)) (hXγ : ∀ z ∈ X, W.γD T W.gam z ∈ X)
    (hXA : ∀ b ∈ W.AΔ, ∀ z ∈ X, b • z ∈ X)
    (hX1 : ∀ z ∈ X, ∃ z' ∈ X, W.γD T W.gam z - z = π' • z') (i : ℕ) (z : W.DD T) (hz : z ∈ X) :
    ∃ y ∈ X, W.γD T W.gam (π' ^ i • z) - c₀ ^ i • (π' ^ i • z) = π' ^ (i + 1) • y := by sorry
