-- Prove2me | Theorems.hex_ae.hex_83.Thm_Formalism_MainNotions_LeviCoordinates_bessel_existence_uniform_of_facts
-- name    : Formalism.MainNotions.LeviCoordinates.bessel_existence_uniform_of_facts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:06:17.649864+00:00
-- url     : https://prove2.me/theorems/ae839404-7e84-43d2-87fc-62726d12d16f
-- title:
--   Levi Coordinates: bessel existence uniform of facts
-- statement:
--   The Levi Coordinates construction uses the bessel existence uniform of facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean#L267-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean#L267-L268

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [instance] BData.hN BData.hI BData.hC BData.vN BData.vI BData.vF

theorem Formalism.MainNotions.LeviCoordinates.bessel_existence_uniform_of_facts (hS : ∀ (D : Formalism.BasicNotions.D7) (C : ℝ), FunctionalContinuityOrder D C → adm2 D → adm6 D → BesselExistenceFacts) : ClosedFormProjectorBound := by sorry
