-- Prove2me | Theorems.hex_cb.hex_63.Thm_GlobalTheory_LocalGlobalChar_ev_ind
-- name    : GlobalTheory.LocalGlobalChar.ev_ind
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:46:55.036508+00:00
-- url     : https://prove2.me/theorems/cb63963e-121f-5b76-973b-2a05f27e9b03
-- title:
--   Local Global Char: ev ind
-- statement:
--   The Local Global Char construction uses the ev ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterTrivialOfLocal.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterTrivialOfLocal.lean#L28-L29

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalGlobalChar
open Filter Topology GlobalTheory.IdemSupport
variable {F : Type} [Field F] [NumberField F]
open Classical

theorem GlobalTheory.LocalGlobalChar.ev_ind (S : Finset (HeightOneSpectrum (𝓞 F))) (u : HeightOneSpectrum (𝓞 F)) :
    evalV F u (ind S) = if u ∈ S then 1 else 0 := by sorry
