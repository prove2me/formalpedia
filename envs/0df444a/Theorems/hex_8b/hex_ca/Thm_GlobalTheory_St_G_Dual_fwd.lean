-- Prove2me | Theorems.hex_8b.hex_ca.Thm_GlobalTheory_St_G_Dual_fwd
-- name    : GlobalTheory.St.G.Dual.fwd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:13:54.613961+00:00
-- url     : https://prove2.me/theorems/8bcae741-f539-588e-a896-89f6151ffd0e
-- title:
--   Dual: fwd
-- statement:
--   The Dual construction uses the fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DualLatticeLocalCharacterization.lean#L102-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DualLatticeLocalCharacterization.lean#L102-L118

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

theorem GlobalTheory.St.G.Dual.fwd (R : Type) [CommRing R] [Algebra F R] (S : Subring R) (L : Submodule (𝓞 E) (Fin n → E))
    (y : Fin n → E ⊗[F] R) (hy : y ∈ latS (F := F) R (tensInt (F := F) R (intOE E) S) (dualL σ J L)) :
    ∀ z ∈ latS (F := F) R (tensInt (F := F) R (intOE E) S) L, hR σ J R z y ∈ tensInt (F := F) R (intOE E) S := by sorry
