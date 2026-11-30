-- Prove2me | Theorems.hex_4a.hex_3e.Thm_P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_aeval__LA_tmul_1990f812a8cb
-- name    : P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_aeval__LA_tmul_1990f812a8cb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:30:37.631141+00:00
-- url     : https://prove2.me/theorems/4a3e3c9c-9534-53ed-a13e-7bed1f46ebe3
-- title:
--   P2 M Formalism Main Notions N Ln34 Universal Lift Frames aeval  LA tmul 1990f812a8cb: P2 M Formalism Main Notions N Ln34 Universal Lift Frames aeval  LA tmul 1990f812a8cb
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Universal Lift Frames aeval  LA tmul 1990f812a8cb construction uses the P2 M Formalism Main Notions N Ln34 Universal Lift Frames aeval  LA tmul 1990f812a8cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/AevalEndApply.lean#L220-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/AevalEndApply.lean#L220-L232

import Definitions.hex_c1.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LevConstOfEv
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_dc.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_AevalEndApply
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 PowerSeries TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W}

theorem P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_aeval__LA_tmul_1990f812a8cb (T : LocLat G Qp LL O) (π' : LetA O n) (c : ZMod n) (P : Polynomial O)
    (e : W.EE) (z : LcQ W T π' c) :
    Polynomial.aeval (γLA W T π' c) P (e ⊗ₜ z) = Polynomial.aeval (W.γE W.gamK).toLinearMap P e ⊗ₜ z := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«UniversalLiftFrames».«aeval_γLA_tmul» := P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_aeval__LA_tmul_1990f812a8cb
