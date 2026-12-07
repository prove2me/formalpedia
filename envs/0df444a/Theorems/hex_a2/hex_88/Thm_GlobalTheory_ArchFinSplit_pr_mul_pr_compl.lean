-- Prove2me | Theorems.hex_a2.hex_88.Thm_GlobalTheory_ArchFinSplit_pr_mul_pr_compl
-- name    : GlobalTheory.ArchFinSplit.pr_mul_pr_compl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:03:21.596705+00:00
-- url     : https://prove2.me/theorems/a2880bed-bccd-57e0-bb6f-5fe394048115
-- title:
--   Arch Fin Split: pr mul pr compl
-- statement:
--   The Arch Fin Split construction uses the pr mul pr compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicUnitaryFiniteInfiniteSplit.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicUnitaryFiniteInfiniteSplit.lean#L29-L35

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryFiniteInfiniteSplit
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ArchFinSplit
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ArchFinSplit.pr_mul_pr_compl {e : A} (he : IsIdempotentElem e) (M : Matrix ι ι R) : pr e M * pr (1 - e) M = M := by sorry
