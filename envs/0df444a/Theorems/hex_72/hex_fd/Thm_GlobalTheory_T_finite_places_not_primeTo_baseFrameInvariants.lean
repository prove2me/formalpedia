-- Prove2me | Theorems.hex_72.hex_fd.Thm_GlobalTheory_T_finite_places_not_primeTo_baseFrameInvariants
-- name    : GlobalTheory.T.finite_places_not_primeTo_baseFrameInvariants
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:30:59.484641+00:00
-- url     : https://prove2.me/theorems/72fd8086-0439-5c76-a4cf-42efc742923e
-- title:
--   T: finite places not prime To base Frame Invariants
-- statement:
--   The T construction uses the finite places not prime To base Frame Invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinitePlacesNotPrimeToBaseFrameInvariantsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinitePlacesNotPrimeToBaseFrameInvariantsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinitePlacesNotPrimeToBaseFrameInvariants
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinitePlacesNotPrimeToBaseFrameInvariantsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_places_not_primeTo_baseFrameInvariants : ∀ (D : D7) (Z : LocDat D), ∀ (u u' : D.what₂.Word) (F00 : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F'0 : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)), Gval F00 F'0 ≠ 0 → ∀ FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS, (∀ p, AtBase Z p F00 F'0 (Tu D u) (Tu D u') (FP p)) → {p : PlF D | ¬ (FP p).PrimeTo}.Finite := by sorry
