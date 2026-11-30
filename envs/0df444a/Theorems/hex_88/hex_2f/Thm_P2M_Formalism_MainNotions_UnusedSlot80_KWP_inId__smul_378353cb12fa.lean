-- Prove2me | Theorems.hex_88.hex_2f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KWP_inId__smul_378353cb12fa
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_KWP_inId__smul_378353cb12fa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:29:13.163201+00:00
-- url     : https://prove2.me/theorems/882f3eb7-2ea4-5a5a-a381-631119f4673e
-- title:
--   P2 M Formalism Main Notions Unused Slot80 KWP in Id  smul 378353cb12fa: P2 M Formalism Main Notions Unused Slot80 KWP in Id  smul 378353cb12fa
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 KWP in Id  smul 378353cb12fa construction uses the P2 M Formalism Main Notions Unused Slot80 KWP in Id  smul 378353cb12fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsGammaPi0EqPi0Mul.lean#L332-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsGammaPi0EqPi0Mul.lean#L332-L338

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_a7.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KWP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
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
open Formalism.MainNotions.UnusedSlot80.ToolsR Formalism.MainNotions.WachCoordinates

theorem P2M_Formalism_MainNotions_UnusedSlot80_KWP_inId__smul_378353cb12fa {a : ZMod n} {e : ℕ} {α : ℕ → ℤ} {f : W.EE} (hf : InIdπ W a e α f) (c : O) :
    InIdπ W a e α (c • f) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«KWP».«inIdπ_smul» := P2M_Formalism_MainNotions_UnusedSlot80_KWP_inId__smul_378353cb12fa
