-- Prove2me | Theorems.hex_d3.hex_a8.Thm_GlobalTheory_HalfDecomp_exists_decomp_one
-- name    : GlobalTheory.HalfDecomp.exists_decomp_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:30:22.550178+00:00
-- url     : https://prove2.me/theorems/d3a8ea8b-d03e-5cab-b731-762b1da60383
-- title:
--   Half Decomp: exists decomp one
-- statement:
--   The Half Decomp construction uses the exists decomp one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HalfAdelicHomDecomposeIsotropicMiddleComplement.lean#L38-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HalfAdelicHomDecomposeIsotropicMiddleComplement.lean#L38-L84

import Mathlib
import Definitions.hex_cf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceHalfAdelicMatrixAddSubgroup
import Definitions.hex_a3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfAdelicHomDecomposeIsotropicMiddleComplement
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

theorem GlobalTheory.HalfDecomp.exists_decomp_one (V V' : HSp D) {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E)
    (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E) (hs : IsIsoSplit V V' C B)
    (K : Matrix (Fin r) (Fin V.rank) D.host.E) (hKC : K * C = 1) (hKB : K * B = 0) :
    ∃ N' : Matrix (Fin V.rank) (Fin r) D.host.E,
      C * K + (B * (V'.gram⁻¹ * adj D B * V.gram) + N' * (adj D C * V.gram)) = 1 := by sorry
