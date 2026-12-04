-- Prove2me | Theorems.hex_a4.hex_1c.Thm_GlobalTheory_Mem_ReadTwist_plc_under_eq_iff
-- name    : GlobalTheory.Mem.ReadTwist.plc_under_eq_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:28:26.941154+00:00
-- url     : https://prove2.me/theorems/a41cc1ae-b40f-5c37-abd4-2ccfd9b6bd3c
-- title:
--   Read Twist: plc under eq iff
-- statement:
--   The Read Twist construction uses the plc under eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinAfMemIntUIff.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinAfMemIntUIff.lean#L78-L87

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_7e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPowUnitsOfUnderEq
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ReadTwist
open Formalism.L2.DIV GlobalTheory.Mem.LocTriv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.Mem.ReadTwist.plc_under_eq_iff (P : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime) :
    Formalism.EigenvalueLevelCeiling.plc (P.under (𝓞 F)) = p ↔ (p : 𝓞 E) ∈ P.asIdeal := by sorry
