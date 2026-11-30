-- Prove2me | Theorems.hex_7b.hex_23.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:35:06.213163+00:00
-- url     : https://prove2.me/theorems/7b234a27-9fdc-4fd4-a7e3-edde71970633
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Phi Powers  D pow letter b4da422a7ba6: P2 M Formalism Main Notions Unused Slot80 Phi Powers  D pow letter b4da422a7ba6
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Phi Powers  D pow letter b4da422a7ba6 construction uses the P2 M Formalism Main Notions Unused Slot80 Phi Powers  D pow letter b4da422a7ba6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsLetOfWin.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsLetOfWin.lean#L25-L33

import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.PhiPowers
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6 (T : LocLat G Qp LL O) (c : ZMod n) (x : W.DD T)
    (hx : (letE c : LetA O n) • x = x) (k : ℕ) :
    (letE (c + (k : ZMod n)) : LetA O n) • ((W.φD T) ^ k) x = ((W.φD T) ^ k) x := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«PhiPowers».«φD_pow_letter» := P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6
