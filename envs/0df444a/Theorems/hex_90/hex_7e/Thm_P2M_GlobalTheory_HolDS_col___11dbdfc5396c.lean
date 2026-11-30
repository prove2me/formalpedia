-- Prove2me | Theorems.hex_90.hex_7e.Thm_P2M_GlobalTheory_HolDS_col___11dbdfc5396c
-- name    : P2M_GlobalTheory_HolDS_col___11dbdfc5396c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:19:37.883298+00:00
-- url     : https://prove2.me/theorems/907e7e73-000c-5bec-b26c-5819908e441b
-- title:
--   P2 M Global Theory Hol DS col   11dbdfc5396c: P2 M Global Theory Hol DS col   11dbdfc5396c
-- statement:
--   The P2 M Global Theory Hol DS col   11dbdfc5396c construction uses the P2 M Global Theory Hol DS col   11dbdfc5396c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InstSecondCountable.lean#L109-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InstSecondCountable.lean#L109-L109

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HolDS
variable {p q : ℕ}

theorem P2M_GlobalTheory_HolDS_col___11dbdfc5396c (Z : Fin p × Fin q → ℂ) : (col Z).toBlocks₁₂ = Matrix.of fun i j => Z (i, j) := by sorry

alias «GlobalTheory».«HolDS».«col₁₂» := P2M_GlobalTheory_HolDS_col___11dbdfc5396c
