-- Prove2me | Theorems.hex_54.hex_e1.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL_inId_mul__e649ab873a46
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_KL_inId_mul__e649ab873a46
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:32:45.220072+00:00
-- url     : https://prove2.me/theorems/54e10f4a-8e8e-4509-8f9a-50ab427ae4c1
-- title:
--   P2 M Formalism Main Notions Unused Slot80 KL in Id mul  e649ab873a46: P2 M Formalism Main Notions Unused Slot80 KL in Id mul  e649ab873a46
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 KL in Id mul  e649ab873a46 construction uses the P2 M Formalism Main Notions Unused Slot80 KL in Id mul  e649ab873a46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillerLevCoreOf.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillerLevCoreOf.lean#L120-L124

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_43.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlgebraMapUnitZpow
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE

theorem P2M_Formalism_MainNotions_UnusedSlot80_KL_inId_mul__e649ab873a46 {a : ZMod n} {e : ℕ} {α : ℕ → ℤ} {f : W.EE} (hf : InId W a e α f) {c : LetA O n}
    (hc : c ∈ W.AΔ) : InId W a e α (ιE c * f) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«KL».«inId_mulι» := P2M_Formalism_MainNotions_UnusedSlot80_KL_inId_mul__e649ab873a46
