-- Prove2me | Theorems.hex_a0.hex_5a.Thm_GlobalTheory_Mem_LiftForms_exists_lvl_proj
-- name    : GlobalTheory.Mem.LiftForms.exists_lvl_proj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:49:36.275655+00:00
-- url     : https://prove2.me/theorems/a05a1181-9db9-5acd-9de2-9cd6ace8759b
-- title:
--   Lift Forms: exists lvl proj
-- statement:
--   The Lift Forms construction uses the exists lvl proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRangeMulVec.lean#L253-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRangeMulVec.lean#L253-L260

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}

theorem GlobalTheory.Mem.LiftForms.exists_lvl_proj (h : BlockHyp B ℓ v0 s) (hZ : ∀ g, ∀ f ∈ Z, B.r g f ∈ Z) {f : B.S.Forms} (hf : f ∈ Z) :
    ∃ x, lvlForm B.S B.r ℓ.P ℓ.ψ x ∈ Z ∧ ∀ y, B.S.csum (lvlForm B.S B.r ℓ.P ℓ.ψ y) (lvlForm B.S B.r ℓ.P ℓ.ψ x) =
      B.S.csum (lvlForm B.S B.r ℓ.P ℓ.ψ y) f := by sorry
