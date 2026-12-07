-- Prove2me | Theorems.hex_7c.hex_d2.Thm_Ad3_SchwartzSpaceL2_UnramifiedWhittakerGL2_characteristic_function_integral_invariant
-- name    : Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.characteristic_function_integral_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:37.171225+00:00
-- url     : https://prove2.me/theorems/7cd2fb4b-66f2-5115-a3fd-5b753bef988b
-- title:
--   Unramified Whittaker GL2: characteristic function integral invariant
-- statement:
--   The Unramified Whittaker GL2 construction uses the characteristic function integral invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacteristicFunctionIntegralInvariant.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacteristicFunctionIntegralInvariant.lean#L24-L36

import Definitions.hex_2c.hex_34.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_Imports
import Definitions.hex_8a.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacteristicFunctionIntegralInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel NNReal
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]

theorem Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.characteristic_function_integral_invariant {k : GL (Fin 2) F} (hk : k ∈ GLnLocal.integralGL F 2) (v : Fin 2 → F) :
    phi0 F (v ᵥ* (k : Matrix (Fin 2) (Fin 2) F)) = phi0 F v := by sorry
