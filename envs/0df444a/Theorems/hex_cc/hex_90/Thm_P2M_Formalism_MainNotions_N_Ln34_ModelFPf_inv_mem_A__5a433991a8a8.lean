-- Prove2me | Theorems.hex_cc.hex_90.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf_inv_mem_A__5a433991a8a8
-- name    : P2M_Formalism_MainNotions_N_Ln34_ModelFPf_inv_mem_A__5a433991a8a8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:31:31.239307+00:00
-- url     : https://prove2.me/theorems/cc900678-a9b6-5cfe-a3ad-e36a1697af8b
-- title:
--   P2 M Formalism Main Notions N Ln34 Model FPf inv mem A  5a433991a8a8: P2 M Formalism Main Notions N Ln34 Model FPf inv mem A  5a433991a8a8
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Model FPf inv mem A  5a433991a8a8 construction uses the P2 M Formalism Main Notions N Ln34 Model FPf inv mem A  5a433991a8a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfG.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfG.lean#L69-L74

import Definitions.hex_d8.hex_2e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfF
import Definitions.hex_2d.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_NinLamPf
import Definitions.hex_6a.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdCondition
import Definitions.hex_4c.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfG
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

theorem P2M_Formalism_MainNotions_N_Ln34_ModelFPf_inv_mem_A__5a433991a8a8 {u u' : LetA O n} (hu : u ∈ W.AΔ) (huu : u' * u = 1) : u' ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«ModelFPf».«inv_mem_AΔ» := P2M_Formalism_MainNotions_N_Ln34_ModelFPf_inv_mem_A__5a433991a8a8
