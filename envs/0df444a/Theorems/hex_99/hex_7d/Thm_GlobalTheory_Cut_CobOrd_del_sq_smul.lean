-- Prove2me | Theorems.hex_99.hex_7d.Thm_GlobalTheory_Cut_CobOrd_del_sq_smul
-- name    : GlobalTheory.Cut.CobOrd.del_sq_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:55:16.903993+00:00
-- url     : https://prove2.me/theorems/997d140e-7c55-5cc6-abbb-a711673a2afe
-- title:
--   Cob Ord: del sq smul
-- statement:
--   The Cob Ord construction uses the del sq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCutCoboundaryModuleLeUnitDelta.lean#L153-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCutCoboundaryModuleLeUnitDelta.lean#L153-L169

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_76.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLe
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCutCoboundaryModuleLeUnitDelta
import Theorems.hex_92.hex_83.Thm_GlobalTheory_Cut_Cob_del_sq_smul
import Theorems.hex_67.hex_b9.Thm_GlobalTheory_Cut_Cob_inSpan_add
import Theorems.hex_90.hex_5b.Thm_GlobalTheory_Cut_Cob_inSpan_mul
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_Cut_Cob_inSpan_scalar
import Theorems.hex_4d.hex_3c.Thm_GlobalTheory_Cut_Cob_length_inf_coboundaries_le_two_mul_rank
import Theorems.hex_5f.hex_d2.Thm_GlobalTheory_Cut_Cob_map_smul_mulVec
import Theorems.hex_a5.hex_b2.Thm_GlobalTheory_Cut_Cob_matKO_sum
import Theorems.hex_07.hex_52.Thm_GlobalTheory_Cut_Cob_mat_ext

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

theorem GlobalTheory.Cut.CobOrd.del_sq_smul (hS : Formalism.MainNotions.IdempotentChoiceDepthZero.IsOrthogonalIdempotentDecomposition D.nd r ρ π S) (Xs : Set (D.nd.X i)) {k : ℕ}
    (ψ : (S.X' → MatN D.nd i) → Matrix (Fin k) (Fin k) (D.nd.O i)) (hE : ψ (Eel D.nd S) = 0)
    (hψ : ∀ f ∈ S.T', ψ (fun x' => f x' • (1 : MatN D.nd i)) = f S.π' • 1)
    (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i))
    (hM : ∀ {m : ℕ} {f : Fin m → S.X' → D.nd.O i} {g : Fin m → GE D.nd},
      (Eel D.nd S = ∑ j, fun x' => f j x' • rO D.nd i r (S.p x') (g j)) →
      ∑ j, (((chiU D.nd i 1 (g j) : (D.nd.O i)ˣ) : D.nd.O i) * f j S.π') • M (g j) = 0)
    (w : KOG (D.nd.O i) k) (hw : d0 (WKG M) w ∈ cocW i r S Xs ψ) :
    (del51 D.nd S S.π' * del51 D.nd S S.π') • w = 0 := by sorry
