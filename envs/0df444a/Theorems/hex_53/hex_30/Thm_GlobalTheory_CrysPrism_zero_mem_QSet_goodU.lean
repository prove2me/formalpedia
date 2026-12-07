-- Prove2me | Theorems.hex_53.hex_30.Thm_GlobalTheory_CrysPrism_zero_mem_QSet_goodU
-- name    : GlobalTheory.CrysPrism.zero_mem_QSet_goodU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:02.380118+00:00
-- url     : https://prove2.me/theorems/53303934-d106-59b4-9fd9-38f202a3ebcb
-- title:
--   Crys Prism: zero mem QSet good U
-- statement:
--   The Crys Prism construction uses the zero mem QSet good U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UniformizerFamilyFrobeniusCongrPow.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UniformizerFamilyFrobeniusCongrPow.lean#L15-L20

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniformizerFamilyFrobeniusCongrPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
  (t : Wq l a →ₐ[ℤ_[l]] O) (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  (e : ℕ)

theorem GlobalTheory.CrysPrism.zero_mem_QSet_goodU : (0 : ZMod a → K⟦X⟧⟦X⟧) ∈ QSet t K e := by sorry
