-- Prove2me | Theorems.hex_4d.hex_5b.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_Eat____f9f0fd1a668c
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_SatW_Eat____f9f0fd1a668c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:35:12.298057+00:00
-- url     : https://prove2.me/theorems/4d5bf9a8-061c-4048-aed0-132f7e9b3a23
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Sat W Eat    f9f0fd1a668c: P2 M Formalism Main Notions Unused Slot80 Sat W Eat    f9f0fd1a668c
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Sat W Eat    f9f0fd1a668c construction uses the P2 M Formalism Main Notions Unused Slot80 Sat W Eat    f9f0fd1a668c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L239-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L239-L243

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_SatW_Eat____f9f0fd1a668c (W : LocWach PD LL O v n) :
    Formalism.MainNotions.DeltaInvariantLattices.Eat (fun _ : ZMod n => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O)) W.π₀ =
      W.π₀ + ((PD.p : ℕ) : LetA O n) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«SatW».«Eat_π₀» := P2M_Formalism_MainNotions_UnusedSlot80_SatW_Eat____f9f0fd1a668c
