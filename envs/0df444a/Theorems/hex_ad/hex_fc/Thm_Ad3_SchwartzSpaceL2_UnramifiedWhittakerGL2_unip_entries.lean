-- Prove2me | Theorems.hex_ad.hex_fc.Thm_Ad3_SchwartzSpaceL2_UnramifiedWhittakerGL2_unip_entries
-- name    : Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.unip_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:10.383711+00:00
-- url     : https://prove2.me/theorems/adfc0ee2-4d7b-58a9-8adc-c98ca4302ea1
-- title:
--   Unramified Whittaker GL2: unip entries
-- statement:
--   The Unramified Whittaker GL2 construction uses the unip entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacteristicFunctionIntegralInvariant.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacteristicFunctionIntegralInvariant.lean#L39-L42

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
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]

theorem Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.unip_entries {u : GL (Fin 2) F} (hu : u ∈ Iwasawa.unipotent F 2) :
    (u : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 ∧ (u : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 ∧
      (u : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by sorry
