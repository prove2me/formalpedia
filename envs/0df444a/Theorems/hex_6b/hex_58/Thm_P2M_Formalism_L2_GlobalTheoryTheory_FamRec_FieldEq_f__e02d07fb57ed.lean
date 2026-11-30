-- Prove2me | Theorems.hex_6b.hex_58.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_f__e02d07fb57ed
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_f__e02d07fb57ed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:57:27.087057+00:00
-- url     : https://prove2.me/theorems/6b587892-5a4c-54ce-8594-74a6401334d4
-- title:
--   P2 M Formalism L2 Global Theory Theory Fam Rec Field Eq f  e02d07fb57ed: P2 M Formalism L2 Global Theory Theory Fam Rec Field Eq f  e02d07fb57ed
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Fam Rec Field Eq f  e02d07fb57ed construction uses the P2 M Formalism L2 Global Theory Theory Fam Rec Field Eq f  e02d07fb57ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L1129-L1129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L1129-L1129

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
open Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
variable {U0 : Type} [Fintype U0] {W : U0 → Type} [∀ u0, Fintype (W u0)] [∀ u0, Nonempty (W u0)] {Top Top' : Type}
  [Fintype Top] [Fintype Top'] {m f f' : ℕ} {A : Data U0 W Top m f} {B : Data U0 W Top' m f'} {eT : Top ≃ Top'}
  {eF : Fin f ≃ Fin f'}
variable (h : FieldEq A B eT eF)
include h

theorem P2M_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_f__e02d07fb57ed : A.η = B.η := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«FamRec».«FieldEq».«fη» := P2M_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_f__e02d07fb57ed
