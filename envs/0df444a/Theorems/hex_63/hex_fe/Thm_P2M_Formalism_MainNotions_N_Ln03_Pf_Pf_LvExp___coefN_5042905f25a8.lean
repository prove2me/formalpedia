-- Prove2me | Theorems.hex_63.hex_fe.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp___coefN_5042905f25a8
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp___coefN_5042905f25a8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:46:30.945521+00:00
-- url     : https://prove2.me/theorems/63fe9379-b6a1-5f68-a526-7f04bb5bfa19
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf Pf Lv Exp   coef N 5042905f25a8: P2 M Formalism Main Notions N Ln03 Pf Pf Lv Exp   coef N 5042905f25a8
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf Pf Lv Exp   coef N 5042905f25a8 construction uses the P2 M Formalism Main Notions N Ln03 Pf Pf Lv Exp   coef N 5042905f25a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvExp.lean#L118-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvExp.lean#L118-L122

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_03.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp___coefN_5042905f25a8 (Lb : LevB W) (s : ℕ) (T : LocLat G Qp LL O) (c : ZMod n) (y : ↥(W.N T))
    (k : ℤ) (ζ : Rs LL PD.p s) :
    ((Pf_LvExp_Φ W s (Dc W T c) (coefN Lb s T c y k) ζ : Dc W T c) : T.V ⊗[Qp] B) =
      Lb.levB T c ζ y k := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«Pf_LvExp_Φ_coefN» := P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp___coefN_5042905f25a8
