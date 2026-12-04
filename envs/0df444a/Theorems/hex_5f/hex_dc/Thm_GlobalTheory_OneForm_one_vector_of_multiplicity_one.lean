-- Prove2me | Theorems.hex_5f.hex_dc.Thm_GlobalTheory_OneForm_one_vector_of_multiplicity_one
-- name    : GlobalTheory.OneForm.one_vector_of_multiplicity_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:02.839481+00:00
-- url     : https://prove2.me/theorems/5fdc1fa5-3faf-55fa-9ad8-252b8870bc1a
-- title:
--   One Form: one vector of multiplicity one
-- statement:
--   The One Form construction uses the one vector of multiplicity one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L309-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L309-L318

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn K G Pl0 T m}

theorem GlobalTheory.OneForm.one_vector_of_multiplicity_one {X : Finset (G → K)} {P : Subgroup G} {ψ : P →* Kˣ} (Tg : Formalism.MainNotions.PrimeDegreeVariant.GoodSet K G)
    (hch : ∀ χ ∈ X, ∃ i, χ = fun g => LinearMap.trace K (Tg.W i) (Tg.tau i g))
    (hM : Formalism.MainNotions.PrimeDegreeVariant.M1 Tg ⟨P, ψ⟩) : OneVector X P ψ := by sorry
