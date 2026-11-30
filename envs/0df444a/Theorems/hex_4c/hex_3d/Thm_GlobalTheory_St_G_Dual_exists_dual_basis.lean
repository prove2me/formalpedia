-- Prove2me | Theorems.hex_4c.hex_3d.Thm_GlobalTheory_St_G_Dual_exists_dual_basis
-- name    : GlobalTheory.St.G.Dual.exists_dual_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:13:21.405734+00:00
-- url     : https://prove2.me/theorems/4c3d48af-9fa8-5db2-82e1-3a6cbfd6dd1e
-- title:
--   Dual: exists dual basis
-- statement:
--   The Dual construction uses the exists dual basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DualLatticeLocalCharacterization.lean#L141-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DualLatticeLocalCharacterization.lean#L141-L171

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_d8.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SelfDualLoc
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlaceStatement
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.St.G.Dual.exists_dual_basis (hJ : J.det ≠ 0) (L : Submodule (𝓞 E) (Fin n → E)) (hL : IsLat L)
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (x y : Fin n → Fin n → E) (s : 𝓞 F), s ∉ v.asIdeal ∧ (∀ i, x i ∈ L) ∧
      (∀ i j, hform (σ : E →+* E) J (x i) (y j) = if i = j then 1 else 0) ∧
      (∀ w : Fin n → E, ∃ c : Fin n → E, w = ∑ j, c j • y j) ∧
      ∀ j, algebraMap F E (s : F) • y j ∈ dualL σ J L := by sorry
