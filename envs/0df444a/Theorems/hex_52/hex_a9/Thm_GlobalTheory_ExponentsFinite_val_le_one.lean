-- Prove2me | Theorems.hex_52.hex_a9.Thm_GlobalTheory_ExponentsFinite_val_le_one
-- name    : GlobalTheory.ExponentsFinite.val_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:56:09.623571+00:00
-- url     : https://prove2.me/theorems/52a9a9b8-114a-55b7-b71d-ee1ee9ae7e4f
-- title:
--   Exponents Finite: val le one
-- statement:
--   The Exponents Finite construction uses the val le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelConstantExponentsFinite.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelConstantExponentsFinite.lean#L9-L22

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelConstantExponentsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder Pointwise
open GlobalTheory GlobalTheory.ExponentsFinite

theorem GlobalTheory.ExponentsFinite.val_le_one {K : Type} [Field K] [NumberField K] (P : HeightOneSpectrum (𝓞 K)) {p s : ℕ}
    (hp : ((p : ℕ) : 𝓞 K) ∈ P.asIdeal) (hs : Nat.Coprime s p) {x : K} (hx : IsIntegral ℤ ((s : K) * x)) :
    P.valuation K x ≤ 1 := by sorry
