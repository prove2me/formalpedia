-- Prove2me | Theorems.hex_8e.hex_cb.Thm_GlobalTheory_AdmFlagSub_le_localized_self
-- name    : GlobalTheory.AdmFlagSub.le_localized_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:13:03.425743+00:00
-- url     : https://prove2.me/theorems/8ecbb688-4dbf-5dc5-a25e-905e80b801eb
-- title:
--   Adm Flag Sub: le localized self
-- statement:
--   The Adm Flag Sub construction uses the le localized self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/XLamLeSmulSupXLamAdmissibleFlag.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/XLamLeSmulSupXLamAdmissibleFlag.lean#L22-L23

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_69.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XLamLeSmulSupXLamAdmissibleFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdmFlagSub
open IsDedekindDomain Formalism.HermitianLatticesTheory
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (p : Ideal R) [hp : p.IsPrime]

theorem GlobalTheory.AdmFlagSub.le_localized_self (L : Submodule R W) : L ≤ localization₂ p L := by sorry
