-- Prove2me | Theorems.hex_97.hex_65.Thm_GlobalTheory_VacUnique_Den_AA_ne_zero
-- name    : GlobalTheory.VacUnique.Den.AA_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:08:29.050811+00:00
-- url     : https://prove2.me/theorems/976523a1-8d50-47ac-a2f0-1f1ced5dc1a7
-- title:
--   Den: AA ne zero
-- statement:
--   The Den construction uses the AA ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ScaledFiniteMatrixMemLattice.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ScaledFiniteMatrixMemLattice.lean#L22-L31

import Mathlib
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_71.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ImportsBis
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.VacUnique
open GlobalTheory GlobalTheory.VacUnique GlobalTheory.VacUnique.Den

theorem GlobalTheory.VacUnique.Den.AA_ne_zero (D : D7) : D.host.AA ≠ 0 := by sorry
