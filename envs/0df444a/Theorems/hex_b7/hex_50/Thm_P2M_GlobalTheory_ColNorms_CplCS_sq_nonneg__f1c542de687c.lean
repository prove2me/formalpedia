-- Prove2me | Theorems.hex_b7.hex_50.Thm_P2M_GlobalTheory_ColNorms_CplCS_sq_nonneg__f1c542de687c
-- name    : P2M_GlobalTheory_ColNorms_CplCS_sq_nonneg__f1c542de687c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:20:05.89177+00:00
-- url     : https://prove2.me/theorems/b7500126-f24c-5967-b70c-7351a30962e5
-- title:
--   P2 M Global Theory Col Norms Cpl CS sq nonneg  f1c542de687c: P2 M Global Theory Col Norms Cpl CS sq nonneg  f1c542de687c
-- statement:
--   The P2 M Global Theory Col Norms Cpl CS sq nonneg  f1c542de687c construction uses the P2 M Global Theory Col Norms Cpl CS sq nonneg  f1c542de687c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoupledClassSumCauchySchwarz.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoupledClassSumCauchySchwarz.lean#L40-L46

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_a5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoupledClassSumCauchySchwarz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.CplCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder Matrix
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem P2M_GlobalTheory_ColNorms_CplCS_sq_nonneg__f1c542de687c {S : GSD K} {v : InfinitePlace K} (h : PosAt S v) (x : S.V) : 0 ≤ (S.pairAt v x x).re := by sorry

alias «GlobalTheory».«ColNorms».«CplCS».«sq_nonneg'» := P2M_GlobalTheory_ColNorms_CplCS_sq_nonneg__f1c542de687c
