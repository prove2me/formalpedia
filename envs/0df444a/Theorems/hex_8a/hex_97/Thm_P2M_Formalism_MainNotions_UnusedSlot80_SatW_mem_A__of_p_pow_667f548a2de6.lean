-- Prove2me | Theorems.hex_8a.hex_97.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_mem_A__of_p_pow_667f548a2de6
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_SatW_mem_A__of_p_pow_667f548a2de6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:36:31.45002+00:00
-- url     : https://prove2.me/theorems/8a97dd40-5065-4a30-9129-63f64c8ca573
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Sat W mem A  of p pow 667f548a2de6: P2 M Formalism Main Notions Unused Slot80 Sat W mem A  of p pow 667f548a2de6
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Sat W mem A  of p pow 667f548a2de6 construction uses the P2 M Formalism Main Notions Unused Slot80 Sat W mem A  of p pow 667f548a2de6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L171-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L171-L179

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem P2M_Formalism_MainNotions_UnusedSlot80_SatW_mem_A__of_p_pow_667f548a2de6 (W : LocWach PD LL O v n) (hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0)
    (k : ℕ) {a : LetA O n} (ha : ((PD.p : ℕ) : LetA O n) ^ k * a ∈ W.AΔ) : a ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«SatW».«mem_AΔ_of_p_pow» := P2M_Formalism_MainNotions_UnusedSlot80_SatW_mem_A__of_p_pow_667f548a2de6
