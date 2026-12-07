-- Prove2me | Theorems.hex_7b.hex_4e.Thm_GlobalTheory_ArchFinSplit_prU_mem
-- name    : GlobalTheory.ArchFinSplit.prU_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:02:58.119207+00:00
-- url     : https://prove2.me/theorems/7b4e5a96-d118-509f-b647-b113c131ba78
-- title:
--   Arch Fin Split: pr U mem
-- statement:
--   The Arch Fin Split construction uses the pr U mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicUnitaryFiniteInfiniteSplit.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicUnitaryFiniteInfiniteSplit.lean#L43-L56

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

theorem GlobalTheory.ArchFinSplit.prU_mem {e : A} (he : IsIdempotentElem e) (c : R →ₐ[A] R) (J : Matrix ι ι R) (g : GL ι R)
    (hg : g ∈ UG c J) : prU he g ∈ UG c J := by sorry
