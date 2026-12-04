-- Prove2me | Theorems.hex_4b.hex_04.Thm_GlobalTheory_HolDict_VoganRoot_nsq_sub_root
-- name    : GlobalTheory.HolDict.VoganRoot.nsq_sub_root
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:37:35.072296+00:00
-- url     : https://prove2.me/theorems/4b042bb1-403a-59bc-b839-ef6a0ff69f2d
-- title:
--   Vogan Root: nsq sub root
-- statement:
--   The Vogan Root construction uses the nsq sub root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VoganNormSqHolomorphicLowestKTypeSubRootLt.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VoganNormSqHolomorphicLowestKTypeSubRootLt.lean#L31-L44

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_58.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VoganNormSqHolomorphicLowestKTypeSubRootLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.VoganRoot
open Finset Formalism.REAL

theorem GlobalTheory.HolDict.VoganRoot.nsq_sub_root {n : ℕ} (u : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    Formalism.REAL.nsq (u - Formalism.REAL.root a b) = Formalism.REAL.nsq u - 2 * (u a - u b) + 2 := by sorry
