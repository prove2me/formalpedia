-- Prove2me | Theorems.hex_a6.hex_8a.Thm_GlobalTheory_SignInnerAdjoint_sgn_sq_one
-- name    : GlobalTheory.SignInnerAdjoint.sgn_sq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:51:13.872439+00:00
-- url     : https://prove2.me/theorems/a68aa1e8-0d45-59ba-bf52-045d4f0fb4e4
-- title:
--   Sign Inner Adjoint: sgn sq one
-- statement:
--   The Sign Inner Adjoint construction uses the sgn sq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InnerWordNeZeroReversedWordNeZero.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InnerWordNeZeroReversedWordNeZero.lean#L14-L16

import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_79.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerWordNeZeroReversedWordNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HolDS
open Formalism.REAL (GlRel IsUnitary IsWeight KHighest root Jm inG)
open Formalism.QuantumDeterminants (lowK IsHCParam)
open Formalism.MainNotions.S (IsURepOn IsIrredOn UJset IsKFin IsKTypeOf IsKStableOn IsDS lowKSub vNormSq)
open CompanionTheory.D.DSIC (KRel KUnit KStab IsSmMod)
open CompanionTheory.D.LK (IsKMod IsMin)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SignInnerAdjoint

theorem GlobalTheory.SignInnerAdjoint.sgn_sq_one {n : ℕ} (ε : Fin n → Bool) (a b : Fin n) :
    (Formalism.REAL.sgn ε a b : ℂ) * (Formalism.REAL.sgn ε a b : ℂ) = 1 := by sorry
