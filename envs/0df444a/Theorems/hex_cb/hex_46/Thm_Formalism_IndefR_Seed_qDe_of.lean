-- Prove2me | Theorems.hex_cb.hex_46.Thm_Formalism_IndefR_Seed_qDe_of
-- name    : Formalism.IndefR.Seed.qDe_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:44:40.067509+00:00
-- url     : https://prove2.me/theorems/cb46fbbe-20a8-5ccc-9733-eaee2b673ae7
-- title:
--   Seed: q De of
-- statement:
--   The Seed construction uses the q De of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/InitialDataUntwistedOfModelChoice.lean#L100-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/InitialDataUntwistedOfModelChoice.lean#L100-L100

import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_06.hex_55.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_InitialDataUntwistedOfModelChoice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Seed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m)

theorem Formalism.IndefR.Seed.qDe_of (L : LevCh D T) (h : L.Is A3.A.μ0) : QDeAt L := by sorry
