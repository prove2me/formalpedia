-- Prove2me | Theorems.hex_b4.hex_c4.Thm_UpperTheory_KN_isLocallyConstant_torsion_push_of_continuous
-- name    : UpperTheory.KN.isLocallyConstant_torsion_push_of_continuous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:15:36.664137+00:00
-- url     : https://prove2.me/theorems/b4c4c5e1-92a6-569e-998c-43db3075f1f7
-- title:
--   KN: is Locally Constant torsion push of continuous
-- statement:
--   The KN construction uses the is Locally Constant torsion push of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/IsLocallyConstantTorsionPushOfContinuous.lean#L7-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/IsLocallyConstantTorsionPushOfContinuous.lean#L7-L59

import Mathlib
import Definitions.hex_53.hex_01.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPres
import Definitions.hex_76.hex_ce.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_AdmissibleLatticesCommensurable
import Definitions.hex_3c.hex_9b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_IsLocallyConstantTorsionPushOfContinuous
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct UpperTheory.KN

theorem UpperTheory.KN.isLocallyConstant_torsion_push_of_continuous :
    ∀ {G O LL Q : Type} [TopologicalSpace G] [CommRing O] [IsDomain O] [IsNoetherianRing O] [Field LL] [TopologicalSpace LL]
      [IsTopologicalRing LL] [Algebra O LL] [IsFractionRing O LL] [AddCommGroup Q] [Module O Q] {a n : ℕ}
      (Y : Submodule O (Fin a → Fin n → LL)) (φ : ↥Y →ₗ[O] Q) (u : G → Fin a → Fin n → LL) (hu : ∀ g, u g ∈ Y) (c : O),
      IsOpen (Set.range (algebraMap O LL)) → Continuous u → c ≠ 0 → (∀ y, c • φ y = 0) →
      IsLocallyConstant fun g => φ ⟨u g, hu g⟩ := by sorry
