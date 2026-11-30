-- Prove2me | Theorems.hex_b3.hex_87.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp___toKsD_c9840f25172f
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp___toKsD_c9840f25172f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:06:05.801172+00:00
-- url     : https://prove2.me/theorems/b387c1e5-4570-57eb-9f35-f77e68aba81f
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf Pf Lv Exp   to Ks D c9840f25172f: P2 M Formalism Main Notions N Ln03 Pf Pf Lv Exp   to Ks D c9840f25172f
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf Pf Lv Exp   to Ks D c9840f25172f construction uses the P2 M Formalism Main Notions N Ln03 Pf Pf Lv Exp   to Ks D c9840f25172f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvExp.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvExp.lean#L100-L104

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

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp___toKsD_c9840f25172f (s : ℕ) (D : Type) [AddCommGroup D] [Module LL D]
    (f : Rs LL PD.p s → D) : Pf_LvExp_Φ W s D (toKsD W s D f) = f := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«Pf_LvExp_Φ_toKsD» := P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp___toKsD_c9840f25172f
