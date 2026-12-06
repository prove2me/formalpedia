-- Prove2me | Theorems.hex_c0.hex_4f.Thm_GlobalTheory_WeilSchrodinger_DblTarget_ugReindex_coe
-- name    : GlobalTheory.WeilSchrodinger.DblTarget.ugReindex_coe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T21:16:11.049097+00:00
-- url     : https://prove2.me/theorems/c04f2a9b-3212-5222-9e39-7b8b689fc1b2
-- title:
--   Dbl Target: ug Reindex coe
-- statement:
--   The Dbl Target construction uses the ug Reindex coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUgReindex.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUgReindex.lean#L130-L133

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (incM)
open GlobalTheory GlobalTheory.WeilSchrodinger GlobalTheory.WeilSchrodinger.DblTarget
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem GlobalTheory.WeilSchrodinger.DblTarget.ugReindex_coe (e : ι ≃ ι') {J : Matrix ι ι E} {J' : Matrix ι' ι' E} (hJ : Matrix.reindex e e J = J')
    (g : GlobalTheory.WeilM.UG c J) :
    (((ugReindex e hJ g : GlobalTheory.WeilM.UG c J') : GL ι' E) : Matrix ι' ι' E) =
      Matrix.reindex e e ((g : GL ι E) : Matrix ι ι E) := by sorry
