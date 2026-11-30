-- Prove2me | Theorems.hex_b2.hex_99.Thm_P2M_GlobalTheory_AdmFlagSub_localization_le_of_le_localization__9860dae34d8d
-- name    : P2M_GlobalTheory_AdmFlagSub_localization_le_of_le_localization__9860dae34d8d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:05:11.733158+00:00
-- url     : https://prove2.me/theorems/b2996313-1e92-5803-8d6d-4bb4ac138537
-- title:
--   P2 M Global Theory Adm Flag Sub localization le of le localization  9860dae34d8d: P2 M Global Theory Adm Flag Sub localization le of le localization  9860dae34d8d
-- statement:
--   The P2 M Global Theory Adm Flag Sub localization le of le localization  9860dae34d8d construction uses the P2 M Global Theory Adm Flag Sub localization le of le localization  9860dae34d8d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/XLamLeSmulSupXLamAdmissibleFlag.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/XLamLeSmulSupXLamAdmissibleFlag.lean#L25-L32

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

theorem P2M_GlobalTheory_AdmFlagSub_localization_le_of_le_localization__9860dae34d8d {L N : Submodule R W} (h : L ≤ localization₂ p N) : localization₂ p L ≤ localization₂ p N := by sorry

alias «GlobalTheory».«AdmFlagSub».«localization_le_of_le_localization₂» := P2M_GlobalTheory_AdmFlagSub_localization_le_of_le_localization__9860dae34d8d
