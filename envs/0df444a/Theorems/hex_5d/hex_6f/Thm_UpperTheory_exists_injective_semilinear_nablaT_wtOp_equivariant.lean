-- Prove2me | Theorems.hex_5d.hex_6f.Thm_UpperTheory_exists_injective_semilinear_nablaT_wtOp_equivariant
-- name    : UpperTheory.exists_injective_semilinear_nablaT_wtOp_equivariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T12:19:57.531026+00:00
-- url     : https://prove2.me/theorems/5d6f1672-ec8e-502b-bbeb-160e3daab12d
-- title:
--   Upper Theory: exists injective semilinear nabla T wt Op equivariant
-- statement:
--   The Upper Theory construction uses the exists injective semilinear nabla T wt Op equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsInjectiveSemilinearNablaTWtOpEquivariant.lean#L151-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsInjectiveSemilinearNablaTWtOpEquivariant.lean#L151-L160

import Mathlib
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_28.hex_e7.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsInjectiveSemilinearNablaTWtOpEquivariant
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.FrameAut Formalism.CohomologicalDescent.DepthNonnegative

theorem UpperTheory.exists_injective_semilinear_nablaT_wtOp_equivariant :
    ∀ (K K' : Type) [CommRing K] [CommRing K'] (io : K ≃+* K') (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
        (mu : ι → ℕ → ℕ) (sh : ι → ℤ), ∃ Φ : NablaT K n mu →+ NablaT K' n mu, Function.Injective Φ ∧ (∀ (c : K) u, Φ (c • u) = io c • Φ u) ∧
          ∀ (g : ι → GL (Fin n) K) u,
            Φ (wtOp K n mu sh g u) = wtOp K' n mu sh (fun τ => Matrix.GeneralLinearGroup.map io.toRingHom (g τ)) (Φ u) := by sorry
