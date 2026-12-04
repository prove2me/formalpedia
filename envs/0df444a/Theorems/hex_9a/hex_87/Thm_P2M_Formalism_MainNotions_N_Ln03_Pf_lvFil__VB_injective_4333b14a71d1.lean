-- Prove2me | Theorems.hex_9a.hex_87.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__VB_injective_4333b14a71d1
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__VB_injective_4333b14a71d1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:04:04.648973+00:00
-- url     : https://prove2.me/theorems/9a87bfa6-43e5-5cd9-a073-a8c069143d76
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf lv Fil  VB injective 4333b14a71d1: P2 M Formalism Main Notions N Ln03 Pf lv Fil  VB injective 4333b14a71d1
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf lv Fil  VB injective 4333b14a71d1 construction uses the P2 M Formalism Main Notions N Ln03 Pf lv Fil  VB injective 4333b14a71d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvFil.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvFil.lean#L62-L64

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_64.hex_58.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvFil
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
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__VB_injective_4333b14a71d1 : Function.Injective (φVB PD (LL := LL) (V := V)) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«lvFil_φVB_injective» := P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__VB_injective_4333b14a71d1
