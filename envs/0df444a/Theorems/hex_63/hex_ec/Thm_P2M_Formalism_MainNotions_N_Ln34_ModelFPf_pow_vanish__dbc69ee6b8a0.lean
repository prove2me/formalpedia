-- Prove2me | Theorems.hex_63.hex_ec.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf_pow_vanish__dbc69ee6b8a0
-- name    : P2M_Formalism_MainNotions_N_Ln34_ModelFPf_pow_vanish__dbc69ee6b8a0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:52:14.845317+00:00
-- url     : https://prove2.me/theorems/63ec7078-09d5-57e0-981a-1dfc336b6696
-- title:
--   P2 M Formalism Main Notions N Ln34 Model FPf pow vanish  dbc69ee6b8a0: P2 M Formalism Main Notions N Ln34 Model FPf pow vanish  dbc69ee6b8a0
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Model FPf pow vanish  dbc69ee6b8a0 construction uses the P2 M Formalism Main Notions N Ln34 Model FPf pow vanish  dbc69ee6b8a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfC.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfC.lean#L72-L75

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

theorem P2M_Formalism_MainNotions_N_Ln34_ModelFPf_pow_vanish__dbc69ee6b8a0 (g : PowerSeries LL) (hg : PowerSeries.constantCoeff g = 0) (m : ℕ) :
    ∀ j < m, PowerSeries.coeff j (g ^ m) = 0 := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«ModelFPf».«pow_vanish'» := P2M_Formalism_MainNotions_N_Ln34_ModelFPf_pow_vanish__dbc69ee6b8a0
