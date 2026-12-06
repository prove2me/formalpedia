-- Prove2me | Theorems.hex_bf.hex_d5.Thm_GlobalTheory_WeilSchrodinger_DblTarget_actB_reindex
-- name    : GlobalTheory.WeilSchrodinger.DblTarget.actB_reindex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T21:15:25.268371+00:00
-- url     : https://prove2.me/theorems/bfd5c5fd-c659-5a8a-8d54-f7d84f556422
-- title:
--   Dbl Target: act B reindex
-- statement:
--   The Dbl Target construction uses the act B reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUgReindex.lean#L159-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUgReindex.lean#L159-L163

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {c : E →ₐ[R] E} [Invertible (2 : R)]
variable [TopologicalSpace R] [TopologicalSpace E] {C : GlobalTheory.WeilM.TestClass R} {ψ : AddChar R ℂ} {ξ : E}
variable {ι ι' β : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype β] [DecidableEq β]
  {JA : Matrix ι ι E} {JB : Matrix β β E} {κ : Type} [Fintype κ]

theorem GlobalTheory.WeilSchrodinger.DblTarget.actB_reindex (e : ι ≃ ι') {J' : Matrix ι' ι' E} (hJ : Matrix.reindex e e JA = J') (g : GlobalTheory.WeilM.UG c JA)
    (w : Matrix β ι E) :
    GlobalTheory.WeilM.actB c (ugReindex e hJ g) (w.submatrix id e.symm) = (GlobalTheory.WeilM.actB c g w).submatrix id e.symm := by sorry
