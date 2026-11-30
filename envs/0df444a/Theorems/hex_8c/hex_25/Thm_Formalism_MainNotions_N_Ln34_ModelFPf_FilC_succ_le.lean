-- Prove2me | Theorems.hex_8c.hex_25.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_FilC_succ_le
-- name    : Formalism.MainNotions.N.Ln34.ModelFPf.FilC_succ_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:52:51.350946+00:00
-- url     : https://prove2.me/theorems/8c25b100-62f7-5c85-aa40-8e872dd9d984
-- title:
--   Model FPf: Fil C succ le
-- statement:
--   The Model FPf construction uses the Fil C succ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfC.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfC.lean#L22-L25

import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Definitions.hex_57.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExtPfMultVEqZero
import Definitions.hex_04.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfC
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

theorem Formalism.MainNotions.N.Ln34.ModelFPf.FilC_succ_le (τ : K →ₐ[Qp] LL) (a : ℤ) :
    Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (a + 1) ≤ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ a := by sorry
