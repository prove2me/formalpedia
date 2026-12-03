-- Prove2me | Theorems.hex_8f.hex_84.Thm_GroundTheory_Arith_SchemeCoh_bijective_pullbackUnitApp_of_isClosedImmersion
-- name    : GroundTheory.Arith.SchemeCoh.bijective_pullbackUnitApp_of_isClosedImmersion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:33:25.430115+00:00
-- url     : https://prove2.me/theorems/8f84e407-a679-5cc1-9291-82dcafcc9efa
-- title:
--   Scheme Coh: bijective pullback Unit App of is Closed Immersion
-- statement:
--   The Scheme Coh construction uses the bijective pullback Unit App of is Closed Immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackUnit.lean#L146-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackUnit.lean#L146-L179

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_43.hex_97.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_PullbackAffine
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X Y : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.bijective_pullbackUnitApp_of_isClosedImmersion (ψ : Y ⟶ X) (F : X.Modules)
    [F.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V) [IsClosedImmersion (ψ ∣_ V)]
    (hkill : ∀ a : Γ(X, V.ι ''ᵁ ⊤), ψ.app (V.ι ''ᵁ ⊤) a = 0 →
      ∀ m : Γ(F, V.ι ''ᵁ ⊤), a • m = 0) :
    Function.Bijective (Etale.pullbackUnitApp ψ F V) := by sorry
