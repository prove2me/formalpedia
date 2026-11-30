-- Prove2me | Theorems.hex_87.hex_8d.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_map_tC_Q
-- name    : GroundTheory.Automorphic.ArchWhittakerC.KT.map_tC_Q
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:24.08313+00:00
-- url     : https://prove2.me/theorems/878d33c1-e778-5c2c-8ac4-656faa6ff64b
-- title:
--   KT: map t C Q
-- statement:
--   The KT construction uses the map t C Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/IsClosedDivisorComponent.lean#L149-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/IsClosedDivisorComponent.lean#L149-L165

import Mathlib
import Definitions.hex_17.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsSmCCre
import Definitions.hex_a0.hex_ac.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsClosedDivisorComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.KT
open Matrix MeasureTheory Complex Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep GL2C H)

theorem GroundTheory.Automorphic.ArchWhittakerC.KT.map_tC_Q (n : ℕ) (q : ℤ) {i : ℕ} (hi : i ≤ n) (a b : ℝ) (x : H) :
    σ (kC (tC a b)) (Q σ n q i x) =
      Complex.exp (I * ((((i : ℝ) + q) * a + ((n : ℝ) - i + q) * b : ℝ) : ℂ)) • Q σ n q i x := by sorry
