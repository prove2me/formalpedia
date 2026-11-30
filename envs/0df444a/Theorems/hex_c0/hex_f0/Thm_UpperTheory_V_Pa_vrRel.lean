-- Prove2me | Theorems.hex_c0.hex_f0.Thm_UpperTheory_V_Pa_vrRel
-- name    : UpperTheory.V.Pa.vrRel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:05:24.801994+00:00
-- url     : https://prove2.me/theorems/c0f07342-38a7-5037-9364-245b7e20ccf4
-- title:
--   Pa: vr Rel
-- statement:
--   The Pa construction uses the vr Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/ClosureIdeal.lean#L22-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/ClosureIdeal.lean#L22-L61

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_d8.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_ClosureIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa

theorem UpperTheory.V.Pa.vrRel :
    ∀ (l : ℕ) [Fact l.Prime] (S : Ctx l), (∀ v (g : Fin S.n → S.L.Gv v), (List.ofFn fun i => S.U.vr (S.G.φ v (g i)) - algebraMap S.U.AA (Matrix (Fin S.n) (Fin S.n) S.U.AA) (algebraMap S.B S.U.AA (S.u.ψ v i (g i)))).prod = 0) ∧ (∀ w, ∀ g ∈ S.G.frame.Iu w, S.U.vr g = 1) ∧ (∀ j, (List.ofFn fun i => S.U.vr (S.P.ph j) - algebraMap S.U.AA (Matrix (Fin S.n) (Fin S.n) S.U.AA) (algebraMap S.B S.U.AA (S.P.U j i))).prod = 0) ∧ (∀ j i, (List.ofFn fun k => if k = i then 1 else S.U.vr (S.P.ph j) - algebraMap S.U.AA (Matrix (Fin S.n) (Fin S.n) S.U.AA) (algebraMap S.B S.U.AA (S.P.U j k))).prod * (S.U.vr (S.P.ta j) - 1 - algebraMap S.U.AA (Matrix (Fin S.n) (Fin S.n) S.U.AA) (algebraMap S.B S.U.AA (S.P.y j i))) = 0) ∧ ∀ i g, algebraMap S.B S.U.AA (S.u.D.lam i (MonoidAlgebra.single g 1)) = (-1) ^ i * (S.U.vr g).charpoly.coeff (S.n - i) := by sorry
