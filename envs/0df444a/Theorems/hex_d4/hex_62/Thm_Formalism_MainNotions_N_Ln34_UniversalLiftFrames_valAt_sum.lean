-- Prove2me | Theorems.hex_d4.hex_62.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_valAt_sum
-- name    : Formalism.MainNotions.N.Ln34.UniversalLiftFrames.valAt_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:45:21.993241+00:00
-- url     : https://prove2.me/theorems/d462f24a-0722-54e1-beb5-1d6805dbf376
-- title:
--   Universal Lift Frames: val At sum
-- statement:
--   The Universal Lift Frames construction uses the val At sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/AevalMemOfStable.lean#L85-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/AevalMemOfStable.lean#L85-L98

import Definitions.hex_dc.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_AevalEndApply
import Definitions.hex_50.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_Imports
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Definitions.hex_4a.hex_ff.Def_Lemmata_PowerMembership_PowMem
import Definitions.hex_f7.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_AevalMemOfStable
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable (T : LocLat G Qp LL O) (π' : LetA O n) (c : ZMod n)
variable {W T π' c}

theorem Formalism.MainNotions.N.Ln34.UniversalLiftFrames.valAt_sum (ζ : LL)
    (hvadd : ∀ x y, x ∈ NcS W T (c - 1) → y ∈ NcS W T (c - 1) →
      valAt W T c ζ (x + y) = valAt W T c ζ x + valAt W T c ζ y)
    (hvsmul : ∀ (a : O) x, x ∈ NcS W T (c - 1) →
      valAt W T c ζ (a • x) = algebraMap O LL a • valAt W T c ζ x)
    {ι : Type*} (s : Finset ι) (co : ι → O) (y : ι → W.DD T) (hy : ∀ i, y i ∈ NcS W T (c - 1)) :
    valAt W T c ζ (∑ i ∈ s, co i • y i) = ∑ i ∈ s, algebraMap O LL (co i) • valAt W T c ζ (y i) := by sorry
