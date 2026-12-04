-- Prove2me | Theorems.hex_ab.hex_b5.Thm_GlobalTheory_MomT_Heis_contDiff_Wx
-- name    : GlobalTheory.MomT.Heis.contDiff_Wx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:18:52.033355+00:00
-- url     : https://prove2.me/theorems/abb5b295-fc17-51f5-8e31-b7f3d186eb4a
-- title:
--   Heis: cont Diff Wx
-- statement:
--   The Heis construction uses the cont Diff Wx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeylHeisenbergOperatorCalculusRational.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeylHeisenbergOperatorCalculusRational.lean#L77-L84

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_0d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.Heis
variable {X : Fields} (A : Amb X) {a b : ℕ}

theorem GlobalTheory.MomT.Heis.contDiff_Wx (x : HomE X.E a b) (F : VCx X.Tau a b → ℂ) (k : ℕ) (hF : ContDiff ℂ k F) :
    ContDiff ℂ k (Wx A x F) := by sorry
