-- Prove2me | Theorems.hex_95.hex_6f.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_inhabitant_but_frobenius
-- name    : Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.inhabitant_but_frobenius
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:44:34.051836+00:00
-- url     : https://prove2.me/theorems/956fcbe8-a16c-49fc-8cdb-17f9d4a6b127
-- title:
--   Herm Frame: inhabitant but frobenius
-- statement:
--   The Herm Frame construction uses the inhabitant but frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/RelativeIndexIdentityLatticeDiscSeven.lean#L129-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/RelativeIndexIdentityLatticeDiscSeven.lean#L129-L140

import Definitions.hex_71.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_AreaCmLNe
import Definitions.hex_8b.hex_9a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MkLeOfDenseRange
import Definitions.hex_bb.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Inert57
import Definitions.hex_9e.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_RelativeIndexIdentityLatticeDiscSeven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
open Formalism.L2.Th1.Top.FrP

theorem Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.inhabitant_but_frobenius :
    CmOK 1 1 2 7 ∧ ¬ 5 ∣ 7 ∧ (¬ ∃ a : ZMod 5, a ^ 2 = -((7 : ℕ) : ZMod 5)) ∧
    (haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩; Nonempty (ℂ ≃+* ℂ_[5])) ∧
    IsLatH L7 1 7 h7 (stdLat L7 (Fin 1)) (LinearEquiv.refl ℂ (Fin 4 × Fin 1 → ℂ)) ∧
    IsIsom (matH (blk4 h7)) (stdH L7 (Fin 4 × Fin 1))
      ((LinearEquiv.refl ℂ (Fin 4 × Fin 1 → ℂ)) : (Fin 4 × Fin 1 → ℂ) →ₗ[ℂ] (Fin 4 × Fin 1 → ℂ)) ∧
    ¬ 5 ∣ relIdx (stdLat L7 (Fin 4 × Fin 1))
      (imgLat ((LinearEquiv.refl ℂ (Fin 4 × Fin 1 → ℂ)) : (Fin 4 × Fin 1 → ℂ) →ₗ[ℂ] (Fin 4 × Fin 1 → ℂ))
        (pow4 (stdLat L7 (Fin 1)))) := by sorry
