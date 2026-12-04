-- Prove2me | Theorems.hex_d1.hex_5c.Thm_GlobalTheory_HalfDecomp_adj_adj
-- name    : GlobalTheory.HalfDecomp.adj_adj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:29:38.010254+00:00
-- url     : https://prove2.me/theorems/d15caae8-90f3-515a-8bb6-3e13ef25123d
-- title:
--   Half Decomp: adj adj
-- statement:
--   The Half Decomp construction uses the adj adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HalfAdelicHomDecomposeIsotropicMiddleComplement.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HalfAdelicHomDecomposeIsotropicMiddleComplement.lean#L16-L19

import Mathlib
import Definitions.hex_cf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceHalfAdelicMatrixAddSubgroup
import Definitions.hex_a3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfAdelicHomDecomposeIsotropicMiddleComplement
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_AutFunCompare_adj_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.HalfAverage
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfDecomp
variable {D : D7}

theorem GlobalTheory.HalfDecomp.adj_adj {a b : ℕ} (A : Matrix (Fin a) (Fin b) D.host.E) : adj D (adj D A) = A := by sorry
