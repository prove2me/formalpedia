-- Prove2me | Theorems.hex_97.hex_f8.Thm_GlobalTheory_PatResidue_zPos_lt
-- name    : GlobalTheory.PatResidue.zPos_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:54:07.763158+00:00
-- url     : https://prove2.me/theorems/97f88e6f-00c5-5346-aaa9-30ec8b3f8971
-- title:
--   Pat Residue: z Pos lt
-- statement:
--   The Pat Residue construction uses the z Pos lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymChainPatternIffPlaceConditions.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymChainPatternIffPlaceConditions.lean#L10-L23

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedLevelPatternToFramePlaces
import Definitions.hex_95.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymChainPatternIffPlaceConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
open GlobalTheory GlobalTheory.PatResidue

theorem GlobalTheory.PatResidue.zPos_lt {κ τ l j : ℕ} (a : Ix (Fin κ ⊕ Fin l) (Fin τ) j) : zPos a < κ + l + j * τ := by sorry
