-- Prove2me | Theorems.hex_6b.hex_ad.Thm_GlobalTheory_T_seeSawLastPeriodFactorization_of_classData
-- name    : GlobalTheory.T.seeSawLastPeriodFactorization_of_classData
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:23:36.499982+00:00
-- url     : https://prove2.me/theorems/6baddde1-fe9b-549d-ae84-7f711d7f6d1d
-- title:
--   T: see Saw Last Period Factorization of class Data
-- statement:
--   The T construction uses the see Saw Last Period Factorization of class Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastPeriodFactorizationOfClassDataStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastPeriodFactorizationOfClassDataStatement.lean#L9-L10

import Mathlib
import Definitions.hex_85.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastPeriodFactorizationOfClassData
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Definitions.hex_94.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastPeriodFactorizationOfClassDataStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.seeSawLastPeriodFactorization_of_classData : ∀ (D : D7) (c : Comm D) (𝒯 : Type) (t : 𝒯 → Tup c), c.Is → (∀ s, (t s).Is) → ClsPinD t → PerX t := by sorry
