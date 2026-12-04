-- Prove2me | Theorems.hex_c0.hex_1b.Thm_GlobalTheory_St_G_LevelConj_mem_loc_iff
-- name    : GlobalTheory.St.G.LevelConj.mem_loc_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:21:29.241477+00:00
-- url     : https://prove2.me/theorems/c01b7799-7a99-566a-ba90-06cb2fcb8e28
-- title:
--   Level Conj: mem loc iff
-- statement:
--   The Level Conj construction uses the mem loc iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalUnitaryLatticesOfLevel.lean#L251-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalUnitaryLatticesOfLevel.lean#L251-L255

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_a0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponents
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterizationStatement
import Definitions.hex_07.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGLConjLatticePairsCovByDvrStatement
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure
import Definitions.hex_a7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLevelLocalDualQuotientLengthOneStatement
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualOfDualFrames
import Definitions.hex_53.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryLatticesOfLevel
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
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.LevelConj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
  (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
variable {sp} {cm : CMData F E} {J : Matrix (Fin n) (Fin n) E}
  (hJ : IsHerm (cm.sig : E →+* E) J) (hdet : J.det ≠ 0)
  (hsig : ∀ x, sp (sigR cm.sig (v.adicCompletion F) x) = swapR _ (sp x))
  (hdiag : ∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a))
include hJ hdet hsig hdiag

theorem GlobalTheory.St.G.LevelConj.mem_loc_iff (L : Submodule (𝓞 E) (Fin n → E)) (y : Fin n → E ⊗[F] v.adicCompletion F) :
    y ∈ loc v L ↔ (fun b => p₁ sp (y b)) ∈ cmp (p₁ sp) L ∧ (fun b => p₂ sp (y b)) ∈ cmp (p₂ sp) L := by sorry
