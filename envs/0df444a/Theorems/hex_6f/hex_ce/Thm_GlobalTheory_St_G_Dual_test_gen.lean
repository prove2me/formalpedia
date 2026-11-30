-- Prove2me | Theorems.hex_6f.hex_ce.Thm_GlobalTheory_St_G_Dual_test_gen
-- name    : GlobalTheory.St.G.Dual.test_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:09:01.802045+00:00
-- url     : https://prove2.me/theorems/6fce7a70-36b7-5e8e-9361-be6d2de4210f
-- title:
--   Dual: test gen
-- statement:
--   The Dual construction uses the test gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DualLatticeLocalCharacterization.lean#L85-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DualLatticeLocalCharacterization.lean#L85-L100

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_d8.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SelfDualLoc
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlaceStatement
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Dual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.St.G.Dual.test_gen (R : Type) [CommRing R] [Algebra F R] (S : Subring R) (L : Submodule (𝓞 E) (Fin n → E))
    (y : Fin n → E ⊗[F] R)
    (h : ∀ a ∈ L, hR σ J R (fun i => inclE (F := F) R (a i)) y ∈ tensInt (F := F) R (intOE E) S) :
    ∀ z ∈ latS (F := F) R (tensInt (F := F) R (intOE E) S) L, hR σ J R z y ∈ tensInt (F := F) R (intOE E) S := by sorry
