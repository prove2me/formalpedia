-- Prove2me | Theorems.hex_73.hex_7e.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil___act_abc8a2f5d599
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil___act_abc8a2f5d599
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:04:40.485631+00:00
-- url     : https://prove2.me/theorems/737effe5-2c89-5b70-85df-d537e852e1b1
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf lv Fil   act abc8a2f5d599: P2 M Formalism Main Notions N Ln03 Pf lv Fil   act abc8a2f5d599
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf lv Fil   act abc8a2f5d599 construction uses the P2 M Formalism Main Notions N Ln03 Pf lv Fil   act abc8a2f5d599 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvFil.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvFil.lean#L66-L71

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

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil___act_abc8a2f5d599 (ρ : Representation LL G V) (g : G) (x : V ⊗[Qp] B) :
    φVB PD (LL := LL) (V := V) (actVB PD ρ g x) = actVB PD ρ g (φVB PD (LL := LL) (V := V) x) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«lvFil_φ_act» := P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil___act_abc8a2f5d599
