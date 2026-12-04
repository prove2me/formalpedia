-- Prove2me | Theorems.hex_a7.hex_03.Thm_Formalism_IndefR_Seed_Frm_framesOKg2_iff
-- name    : Formalism.IndefR.Seed.Frm.framesOKg2_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:58:37.826088+00:00
-- url     : https://prove2.me/theorems/a703a2de-6f00-5d45-ba60-1f826c77829c
-- title:
--   Frm: frames OKg2 iff
-- statement:
--   The Frm construction uses the frames OKg2 iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/NormalFrameClauses.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/NormalFrameClauses.lean#L40-L44

import Definitions.hex_a4.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_FramesOKg2
import Definitions.hex_03.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistGOfFramesExist
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.IndefR.Mi IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.Frm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem Formalism.IndefR.Seed.Frm.framesOKg2_iff (Rl : RealDat3 D A3 Ks) :
    FramesOKg2 Rl ↔ NormalFrameConditionsDiagonal Rl.toRealDat.Pg Rl.toRealDat.βY Rl.toRealDat.βW := by sorry
