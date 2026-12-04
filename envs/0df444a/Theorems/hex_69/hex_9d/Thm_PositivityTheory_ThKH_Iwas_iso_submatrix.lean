-- Prove2me | Theorems.hex_69.hex_9d.Thm_PositivityTheory_ThKH_Iwas_iso_submatrix
-- name    : PositivityTheory.ThKH.Iwas.iso_submatrix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:38:22.856602+00:00
-- url     : https://prove2.me/theorems/699d4844-7eb1-570b-91fc-5e208d4174d6
-- title:
--   Iwas: iso submatrix
-- statement:
--   The Iwas construction uses the iso submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/IwasMain.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/IwasMain.lean#L24-L28

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_7d.hex_51.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasLoc
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Iwas
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG PositivityTheory.ThK
open GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
variable {L : Type} [Field L] {c : L →+* L} {m : ℕ}

theorem PositivityTheory.ThKH.Iwas.iso_submatrix {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {A N : Matrix ι ι L} (h : Iso c A A N) :
    Iso c (A.submatrix e e) (A.submatrix e e) (N.submatrix e e) := by sorry
