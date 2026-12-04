-- Prove2me | Theorems.hex_c5.hex_93.Thm_GlobalTheory_TypeCharProduct_ind_eq_hcL
-- name    : GlobalTheory.TypeCharProduct.ind_eq_hcL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:22:11.809594+00:00
-- url     : https://prove2.me/theorems/c593d5e3-1e23-549b-8234-4104c4523a27
-- title:
--   Type Char Product: ind eq hc L
-- statement:
--   The Type Char Product construction uses the ind eq hc L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInducedTypeCharEqProductList.lean#L216-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInducedTypeCharEqProductList.lean#L216-L234

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
import Definitions.hex_0e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInducedTypeCharEqProductList
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel GlobalTheory.GLq
open scoped Classical
open GlobalTheory GlobalTheory.TypeCharProduct
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TypeCharProduct.ind_eq_hcL (L : List (Pc p)) (hL : ∀ q ∈ L, IsClass q.2) (n : ℕ) (σ : Fin (degL L) → Fin n)
    (hσ : Function.Bijective σ) (P : Gn p n → Prop) (f : Gn p n → ℂ)
    (hP : ∀ g, P g ↔ stdP L _ ((g : Mt p n).submatrix σ σ))
    (hf : ∀ g, P g → f g = stdF L _ ((g : Mt p n).submatrix σ σ)) : ind P f = hcL L n := by sorry
