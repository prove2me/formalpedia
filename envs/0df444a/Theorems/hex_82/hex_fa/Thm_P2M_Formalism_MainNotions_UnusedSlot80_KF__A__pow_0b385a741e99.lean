-- Prove2me | Theorems.hex_82.hex_fa.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KF__A__pow_0b385a741e99
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_KF__A__pow_0b385a741e99
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:36:49.05353+00:00
-- url     : https://prove2.me/theorems/82fa0fa6-e033-5f26-a0f5-07a45d3dfa55
-- title:
--   P2 M Formalism Main Notions Unused Slot80 KF  A  pow 0b385a741e99: P2 M Formalism Main Notions Unused Slot80 KF  A  pow 0b385a741e99
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 KF  A  pow 0b385a741e99 construction uses the P2 M Formalism Main Notions Unused Slot80 KF  A  pow 0b385a741e99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PsCoprimeOf.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PsCoprimeOf.lean#L33-L38

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL Formalism.MainNotions.UnusedSlot80.ToolsR Formalism.MainNotions.WachCoordinates
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}

theorem P2M_Formalism_MainNotions_UnusedSlot80_KF__A__pow_0b385a741e99 (W : LocWach PD LL O v n) (g : W.Gam) (t : ℕ) (a : LetA O n) :
    W.γA g ((W.φA ^ t) a) = (W.φA ^ t) (W.γA g a) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«KF».«γA_φpow» := P2M_Formalism_MainNotions_UnusedSlot80_KF__A__pow_0b385a741e99
