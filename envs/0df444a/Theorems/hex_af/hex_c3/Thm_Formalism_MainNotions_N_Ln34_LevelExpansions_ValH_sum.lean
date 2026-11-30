-- Prove2me | Theorems.hex_af.hex_c3.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_ValH_sum
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.ValH.sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:22:29.725804+00:00
-- url     : https://prove2.me/theorems/afc38cb0-4477-5040-8481-7646b8203b33
-- title:
--   Val H: sum
-- statement:
--   The Val H construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PiNSOfPi.lean#L124-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PiNSOfPi.lean#L124-L135

import Definitions.hex_b2.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LevelValueSmul
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_c1.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PiNSOfPi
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
variable {W}

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.ValH.sum {T : LocLat G Qp LL O} {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {π' : LetA O n}
    {c : ZMod n} (H : ValH W T Pt π' c) {τ : K →ₐ[Qp] LL} {ζ : LL} (hpt : Pt c ζ τ) {ι : Type}
    (s : Finset ι) (o : ι → O) (y : ι → W.DD T) (hy : ∀ j, y j ∈ NcS W T (c - 1)) :
    valAt W T c ζ (∑ j ∈ s, o j • y j) = ∑ j ∈ s, algebraMap O LL (o j) • valAt W T c ζ (y j) := by sorry
