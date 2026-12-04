-- Prove2me | Theorems.hex_98.hex_17.Thm_GlobalTheory_Mem_Col2_DetSpec_val_le_of_mem_hatL
-- name    : GlobalTheory.Mem.Col2.DetSpec.val_le_of_mem_hatL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:45:15.627956+00:00
-- url     : https://prove2.me/theorems/98171b1f-2c43-5943-b495-872e648d6f93
-- title:
--   Det Spec: val le of mem hat L
-- statement:
--   The Det Spec construction uses the val le of mem hat L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValDetSubOneLt.lean#L82-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValDetSubOneLt.lean#L82-L98

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.CharValCompare (IsFr dt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DetSpec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E]

theorem GlobalTheory.Mem.Col2.DetSpec.val_le_of_mem_hatL (P : HeightOneSpectrum (𝓞 E)) {y : Fin n → AfE F E}
    (hy : y ∈ Formalism.L2.Herm.hatL (F := F) (stdLat E n)) (i : Fin n) : Valued.v (adAt F P (y i)) ≤ 1 := by sorry
