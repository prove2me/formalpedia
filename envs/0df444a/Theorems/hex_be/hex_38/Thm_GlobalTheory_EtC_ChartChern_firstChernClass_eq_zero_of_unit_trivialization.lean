-- Prove2me | Theorems.hex_be.hex_38.Thm_GlobalTheory_EtC_ChartChern_firstChernClass_eq_zero_of_unit_trivialization
-- name    : GlobalTheory.EtC.ChartChern.firstChernClass_eq_zero_of_unit_trivialization
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:22.669752+00:00
-- url     : https://prove2.me/theorems/be3812ea-8677-53ea-8b1b-d5a059bd35ed
-- title:
--   Chart Chern: first Chern Class eq zero of unit trivialization
-- statement:
--   The Chart Chern construction uses the first Chern Class eq zero of unit trivialization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassEqZeroOfUnitTrivialization.lean#L13-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassEqZeroOfUnitTrivialization.lean#L13-L136

import Mathlib
import Definitions.hex_c3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondInclusionProjection
import Definitions.hex_16.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddi
import Definitions.hex_d8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassEqZeroOfUnitTrivialization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.PStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ChartChern
open CochainComplex CochainComplex.HomComplex GlobalTheory.EtC.ClsSpec GlobalTheory.EtC.ChernSpec
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.EtC.ChartChern.firstChernClass_eq_zero_of_unit_trivialization (q : ℕ) [NeZero q] {E : Spc} (L : E ⟶ ofCat (glCat 1)) (hE : Inv q E)
    (s : ∀ U : Scheme.{0}, Sx E 0 U → (Γ(U, ⊤))ˣ)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E 0 U), s V (x.res g) = umap g (s U x))
    (hL : ∀ (U : Scheme.{0}) (x : Sx E 1 U), s U (x.face 1) = lineUnit L x * s U (x.face 0)) :
    c1 q L = 0 := by sorry
