-- Prove2me | Theorems.hex_6a.hex_26.Thm_GlobalTheory_T_noDecompositionInvariants_aboveL_of_noHodgeJump
-- name    : GlobalTheory.T.noDecompositionInvariants_aboveL_of_noHodgeJump
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:44:27.142993+00:00
-- url     : https://prove2.me/theorems/6a26a344-28ae-5ba3-854d-23e748b6e833
-- title:
--   T: no Decomposition Invariants above L of no Hodge Jump
-- statement:
--   The T construction uses the no Decomposition Invariants above L of no Hodge Jump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoDecompositionInvariantsAboveLOfNoHodgeJumpStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoDecompositionInvariantsAboveLOfNoHodgeJumpStatement.lean#L10-L11

import Mathlib
import Definitions.hex_f6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDecompositionInvariantsAboveLOfNoHodgeJump
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_9c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDecompositionInvariantsAboveLOfNoHodgeJumpStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.noDecompositionInvariants_aboveL_of_noHodgeJump : ∀ (D : D7) (bkP : BlochKatoReduction.BK D) (i : D.ntw.Tw) (s : D.ntw.Sig i), NoJump bkP i s → ∀ v ∈ placesOver D.host.E (D.ntw.l i), NoInv i (Tmat i s) v := by sorry
