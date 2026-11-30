-- Prove2me | Theorems.hex_4b.hex_cf.Thm_GlobalTheory_IwahoriRegular_regular_split
-- name    : GlobalTheory.IwahoriRegular.regular_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:42:47.992711+00:00
-- url     : https://prove2.me/theorems/4bcf0032-ad37-5cc4-a7b3-dff44dc16f3e
-- title:
--   Iwahori Regular: regular split
-- statement:
--   The Iwahori Regular construction uses the regular split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwahoriRegularSplit.lean#L9-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwahoriRegularSplit.lean#L9-L44

import Mathlib
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Definitions.hex_3a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDiagOfLower
import Definitions.hex_6f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwahoriRegularSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial ValuativeRel
open GlobalTheory GlobalTheory.IwahoriRegular

theorem GlobalTheory.IwahoriRegular.regular_split : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) (ϖ : kˣ),
  ValuativeRel.valuation k (ϖ : k) = ValuativeRel.uniformizer k →
  ∀ ν : Fin N → ℤ, StrictAnti ν → ∀ x ∈ GlobalTheory.SmGL.iwahori k (Fin N), ∀ y ∈ GlobalTheory.SmGL.iwahori k (Fin N),
    let g := x * GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν * y
    (g : Matrix (Fin N) (Fin N) k).charpoly.Separable ∧ (g : Matrix (Fin N) (Fin N) k).charpoly.Splits := by sorry
