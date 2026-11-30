-- Prove2me | Theorems.hex_65.hex_b0.Thm_Formalism_L2_Th1_A_QuadraticFlow_der_mul
-- name    : Formalism.L2.Th1.A.QuadraticFlow.der_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:19:27.397912+00:00
-- url     : https://prove2.me/theorems/65b0279e-4dee-4d5d-a2a4-419c24b5f430
-- title:
--   Quadratic Flow: der mul
-- statement:
--   The Quadratic Flow construction uses the der mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FlowTwo.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FlowTwo.lean#L12-L12

import Definitions.hex_45.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementF
import Definitions.hex_ae.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.QuadraticFlow
variable {A : Type u} [CommRing A] {D : A → A}

theorem Formalism.L2.Th1.A.QuadraticFlow.der_mul (h : IsDer D) (a b : A) : D (a * b) = a * D b + b * D a := by sorry
