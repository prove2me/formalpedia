-- Prove2me | Theorems.hex_c6.hex_32.Thm_GlobalTheory_OneForm_imageLe_of_type
-- name    : GlobalTheory.OneForm.imageLe_of_type
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:29:42.475586+00:00
-- url     : https://prove2.me/theorems/c6323eb1-ae16-594a-9a0c-249aa5c6aa49
-- title:
--   One Form: image Le of type
-- statement:
--   The One Form construction uses the image Le of type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L266-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L266-L284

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

theorem GlobalTheory.OneForm.imageLe_of_type (hX : ∀ χ ∈ A.X, IsAbsIrrChar χ) (X : CxData A.fam.amb) (ρ : Representation ℂ G X.EE)
    (heq : ThetaEquivariant X ρ) (P : Subgroup G) (ψ : P →* Kˣ) (hgen : ∀ χ ∈ A.X, typeSum P ψ χ ≠ 0)
    (h : ImageLe X P ψ) (P' : Subgroup G) (ψ' : P' →* Kˣ) : ImageLe X P' ψ' := by sorry
