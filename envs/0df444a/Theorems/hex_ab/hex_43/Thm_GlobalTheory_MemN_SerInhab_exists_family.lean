-- Prove2me | Theorems.hex_ab.hex_43.Thm_GlobalTheory_MemN_SerInhab_exists_family
-- name    : GlobalTheory.MemN.SerInhab.exists_family
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:51:19.767432+00:00
-- url     : https://prove2.me/theorems/ab435d1c-9ea3-53e3-ab83-7e09a6543431
-- title:
--   Ser Inhab: exists family
-- statement:
--   The Ser Inhab construction uses the exists family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCharpoly.lean#L112-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCharpoly.lean#L112-L164

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.SerInhab

theorem GlobalTheory.MemN.SerInhab.exists_family {G S : Type} [Group G] [Finite G] (c : G → S) (hc : Function.Surjective c)
    (hconj : ∀ x y, c (x * y) = c (y * x)) [Fintype S] :
    ∃ (q : S → MonoidAlgebra ℂ G), (∀ i, q i * q i = q i) ∧ (∀ i a, q i * a = a * q i) ∧
      (∀ i j, i ≠ j → q i * q j = 0) ∧ (∀ i, q i ≠ 0) ∧ ∑ i, q i = 1 := by sorry
