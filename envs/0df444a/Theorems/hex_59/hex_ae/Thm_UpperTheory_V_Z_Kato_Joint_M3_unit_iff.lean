-- Prove2me | Theorems.hex_59.hex_ae.Thm_UpperTheory_V_Z_Kato_Joint_M3_unit_iff
-- name    : UpperTheory.V.Z.Kato.Joint.M3.unit_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:30:16.69212+00:00
-- url     : https://prove2.me/theorems/59aeca1f-0602-52e8-9b8c-2e417344f2a5
-- title:
--   M3: unit iff
-- statement:
--   The M3 construction uses the unit iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/ExistsFiniteExtEisensteinUnitFunctionalMem.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/ExistsFiniteExtEisensteinUnitFunctionalMem.lean#L90-L91

import Definitions.hex_ef.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_RhoFrob
import Definitions.hex_f1.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ExistsFiniteExtEisensteinUnitFunctionalMem
import Theorems.hex_03.hex_44.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M3
import Theorems.hex_da.hex_43.Thm_GlobalTheory_Member_Arch_unit_iff
import Theorems.hex_e5.hex_ac.Thm_GlobalTheory_SplitPlace_unit_iff
import Theorems.hex_73.hex_6a.Thm_GlobalTheory_TorusPull_unit_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.EisM
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Joint UpperTheory.V.Z.Kato.Joint.M3
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.V.Z.Kato.Joint.M3.unit_iff {M : ℕ} (hM : 1 ≤ M) (y : ℕ) : IsUnit (y : ZMod (l ^ M)) ↔ ¬ l ∣ y := by sorry
