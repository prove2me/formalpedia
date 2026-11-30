-- Prove2me | Theorems.hex_8e.hex_47.Thm_Formalism_MainNotions_N_Ln34_MQ_range_iff
-- name    : Formalism.MainNotions.N.Ln34.MQ.range_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:02:48.818384+00:00
-- url     : https://prove2.me/theorems/8e477f5f-39f9-4280-ade0-6dcd2140b169
-- title:
--   MQ: range iff
-- statement:
--   The MQ construction uses the range iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfA.lean#L214-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfA.lean#L214-L242

import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpansionFormAll
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
variable {W T}

theorem Formalism.MainNotions.N.Ln34.MQ.range_iff {ι : Type} [Fintype ι] [DecidableEq ι] (π' : LetA O n) (c : ZMod n) (bL : Basis ι O (LcQ W T π' c))
    (z : LA W T π' c) :
    z ∈ LinearMap.range (toLA W T π' c ⊤) ↔
      ∀ i, ∃ g ∈ W.AΔ, TensorProduct.equivFinsuppOfBasisRight bL z i =
        algebraMap (LetA O n) W.EE ((letE c : LetA O n) * g) := by sorry
