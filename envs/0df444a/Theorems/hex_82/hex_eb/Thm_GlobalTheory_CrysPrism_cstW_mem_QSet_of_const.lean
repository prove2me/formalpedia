-- Prove2me | Theorems.hex_82.hex_eb.Thm_GlobalTheory_CrysPrism_cstW_mem_QSet_of_const
-- name    : GlobalTheory.CrysPrism.cstW_mem_QSet_of_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:05.894589+00:00
-- url     : https://prove2.me/theorems/82eba1c0-4d82-59a4-8152-b50b587ca19a
-- title:
--   Crys Prism: cst W mem QSet of const
-- statement:
--   The Crys Prism construction uses the cst W mem QSet of const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffFamilyFrobeniusCongrPow.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffFamilyFrobeniusCongrPow.lean#L13-L23

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_0c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffFamilyFrobeniusCongrPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
  (t : Wq l a →ₐ[ℤ_[l]] O) (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  (e : ℕ)

theorem GlobalTheory.CrysPrism.cstW_mem_QSet_of_const (c : Wq l a) : cstW t K c ∈ QSet t K e := by sorry
