-- Prove2me | Theorems.hex_6a.hex_c0.Thm_GlobalTheory_Mem_LiftForms_exists_coord
-- name    : GlobalTheory.Mem.LiftForms.exists_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:49:10.654479+00:00
-- url     : https://prove2.me/theorems/6ac06f88-88d1-53d3-93a9-949cb2772b38
-- title:
--   Lift Forms: exists coord
-- statement:
--   The Lift Forms construction uses the exists coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRangeMulVec.lean#L285-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRangeMulVec.lean#L285-L309

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
variable {σ : K →+* ℂ} {H M ML : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M] [AddCommGroup ML] [Module K ML]
omit [FiniteDimensional ℂ M]

theorem GlobalTheory.Mem.LiftForms.exists_coord (j : B.S.Forms →ₛₗ[σ] H) (hj : Function.Injective j) (jM : ML →ₛₗ[σ] M) (hjM : Function.Injective jM)
    (eV : M →ₗ[ℂ] H) (heV : Function.Injective eV)
    (hrat : Set.range (fun x => eV (jM x)) = j '' lvlForms B.S B.r ℓ.P ℓ.ψ) :
    ∃ e : (Fin (B.S.lvlDim B.r ℓ.P ℓ.ψ) → K) ≃ₗ[K] ML, ∀ x, eV (jM (e x)) = j (lvlForm B.S B.r ℓ.P ℓ.ψ x) := by sorry
