-- Prove2me | Theorems.hex_7f.hex_eb.Thm_GlobalTheory_Cut_CobOrd_sum_blocks
-- name    : GlobalTheory.Cut.CobOrd.sum_blocks
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:53:55.370066+00:00
-- url     : https://prove2.me/theorems/7feb5669-1bf8-5779-86f9-2364a05bd34f
-- title:
--   Cob Ord: sum blocks
-- statement:
--   The Cob Ord construction uses the sum blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCutCoboundaryModuleLeUnitDelta.lean#L119-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCutCoboundaryModuleLeUnitDelta.lean#L119-L151

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_76.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLe
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCutCoboundaryModuleLeUnitDelta
import Theorems.hex_67.hex_b9.Thm_GlobalTheory_Cut_Cob_inSpan_add
import Theorems.hex_90.hex_5b.Thm_GlobalTheory_Cut_Cob_inSpan_mul
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_Cut_Cob_inSpan_scalar
import Theorems.hex_4d.hex_3c.Thm_GlobalTheory_Cut_Cob_length_inf_coboundaries_le_two_mul_rank
import Theorems.hex_5f.hex_d2.Thm_GlobalTheory_Cut_Cob_map_smul_mulVec
import Theorems.hex_a5.hex_b2.Thm_GlobalTheory_Cut_Cob_matKO_sum
import Theorems.hex_07.hex_52.Thm_GlobalTheory_Cut_Cob_mat_ext
import Theorems.hex_3c.hex_e9.Thm_GlobalTheory_Cut_Cob_sum_blocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory.Cut.Cob (length_inf_coboundaries_le_two_mul_rank inSpan_add inSpan_mul inSpan_scalar mat_ext map_smul_mulVec matKO_sum)
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.CobOrd
variable {D : D7} {i : D.nd.Loc} {r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))}
  {ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))} {π : D.nd.X i} {S : IdempotentChoiceData D.nd i}

theorem GlobalTheory.Cut.CobOrd.sum_blocks (hS : Formalism.MainNotions.IdempotentChoiceDepthZero.IsOrthogonalIdempotentDecomposition D.nd r ρ π S)
    {m : ℕ} {f : Fin m → S.X' → D.nd.O i} {g : Fin m → GE D.nd}
    (e : Eel D.nd S = ∑ j, fun x' => f j x' • rO D.nd i r (S.p x') (g j)) :
    ∑ j, f j S.π' • rhoO D.nd i ρ π (g j) = 0 ∧
      ∀ c : Fin D.R.t, ∑ j, f j S.π' * ((chiU D.nd i ((c : ℕ) + 1) (g j) : (D.nd.O i)ˣ) : D.nd.O i) =
        if (c : ℕ) = 0 then del51 D.nd S S.π' else 0 := by sorry
