-- Prove2me | Theorems.hex_8f.hex_3d.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_mem_LamLA
-- name    : Formalism.MainNotions.N.Ln34.ModelFPf.mem_LamLA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:38:40.211691+00:00
-- url     : https://prove2.me/theorems/8f3d4596-d19f-4cc8-b314-6a15da6312cc
-- title:
--   Model FPf: mem Lam LA
-- statement:
--   The Model FPf construction uses the mem Lam LA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfB.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfB.lean#L117-L119

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ModelFPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)

theorem Formalism.MainNotions.N.Ln34.ModelFPf.mem_LamLA (x : LA W T π' c) :
    x ∈ LamLA W T π' Eπ h' c ⊤ ↔
      smulLA W T π' c (Eπ ^ h') x ∈ LinearMap.range (toLA W T π' c ⊤) := by sorry
