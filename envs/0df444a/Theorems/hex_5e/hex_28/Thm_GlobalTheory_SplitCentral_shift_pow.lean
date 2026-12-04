-- Prove2me | Theorems.hex_5e.hex_28.Thm_GlobalTheory_SplitCentral_shift_pow
-- name    : GlobalTheory.SplitCentral.shift_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:32.189651+00:00
-- url     : https://prove2.me/theorems/5e28351e-a3bb-5106-8040-63eebe00440e
-- title:
--   Split Central: shift pow
-- statement:
--   The Split Central construction uses the shift pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L90-L95

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitCentral

theorem GlobalTheory.SplitCentral.shift_pow {D : D7} (ϖ : D.host.E) (hϖ : ϖ ≠ 0) (d : List ℤ) (i : ℕ) (hi : i < d.length) :
    finPart D (incA D (ϖ ^ ((d.map (· + 1)).getD i 0))) =
      finPart D (incA D ϖ) * finPart D (incA D (ϖ ^ (d.getD i 0))) := by sorry
