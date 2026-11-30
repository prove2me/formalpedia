-- Prove2me | Theorems.hex_be.hex_c2.Thm_GlobalTheory_DeepCover_isIsot_span
-- name    : GlobalTheory.DeepCover.isIsot_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:45:07.584203+00:00
-- url     : https://prove2.me/theorems/bec28b46-26f2-545d-8cba-d2062f52840b
-- title:
--   Deep Cover: is Isot span
-- statement:
--   The Deep Cover construction uses the is Isot span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentOrbitCover.lean#L16-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentOrbitCover.lean#L16-L45

import Mathlib
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_0f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallFundamentalSetRealUnipotentStatement
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_78.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFlagIsotropicSelfDual
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConsecutiveRatioLeRpow
import Definitions.hex_7d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallSizeCanonicalFlagPiecesPropertiesStatement
import Definitions.hex_d8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentOrbitCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep Formalism.HN
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.DeepCover

theorem GlobalTheory.DeepCover.isIsot_span (I : AutInst) (x : I.GA) (R : Submodule (𝓞 I.E) (Fin I.n → I.E)) (h0 : R ≠ ⊥)
    (h : R ≤ perpIn I x R) : I.IsIsot (Submodule.span I.E (R : Set (Fin I.n → I.E))) := by sorry
