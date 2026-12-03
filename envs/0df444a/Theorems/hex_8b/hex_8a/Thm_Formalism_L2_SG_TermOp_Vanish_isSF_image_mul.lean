-- Prove2me | Theorems.hex_8b.hex_8a.Thm_Formalism_L2_SG_TermOp_Vanish_isSF_image_mul
-- name    : Formalism.L2.SG.TermOp.Vanish.isSF_image_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:59:35.737158+00:00
-- url     : https://prove2.me/theorems/8b8a70e0-0e06-5b01-9fe3-df5164aba750
-- title:
--   Vanish: is SF image mul
-- statement:
--   The Vanish construction uses the is SF image mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/Vanish.lean#L42-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/Vanish.lean#L42-L60

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Formalism.L2.SG.TermOp.Vanish.isSF_image_mul {S S' : Set G} (z : G) (hS : ∀ s, s ∈ S' ↔ z⁻¹ * s * z ∈ S) {Ω : Set G}
    (hΩ : IsSF S Ω) : IsSF S' ((fun x => z * x) '' Ω) := by sorry
