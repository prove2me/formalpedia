-- Prove2me | Theorems.hex_b2.hex_b2.Thm_UpperTheory_V_Pa_BC_til_sp
-- name    : UpperTheory.V.Pa.BC.til_sp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:42.114501+00:00
-- url     : https://prove2.me/theorems/b2b22600-04b4-40ce-8ce3-5eb259b8e779
-- title:
--   BC: til sp
-- statement:
--   The BC construction uses the til sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/TilSp.lean#L55-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/TilSp.lean#L55-L105

import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
import Definitions.hex_b0.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_TilMvps
import Definitions.hex_aa.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_TilQuot
import Definitions.hex_09.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_TilSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open scoped TensorProduct

theorem UpperTheory.V.Pa.BC.til_sp :
    ∀ (O O' : Type) [CommRing O] [CommRing O'] [Algebra O O'] [Module.Finite O O'] [Module.Free O O'] (B : Type) [CommRing B] [Algebra O B] (q n : ℕ) (P : Fin q → Polynomial B) (ut : Fin q → Fin n → B), ∃ τ : Til O O' (Sp P ut) ≃ₐ[O'] Sp (fun j => (P j).map (Til.ι O O' B)) (fun j i => Til.ι O O' B (ut j i)), (∀ a, τ (Til.map O' (IsScalarTower.toAlgHom O B (Sp P ut)) a) = algebraMap (Til O O' B) _ a) ∧ ∀ j i, τ (Til.ι O O' _ (Sp.u P ut j i)) = Sp.u _ _ j i := by sorry
