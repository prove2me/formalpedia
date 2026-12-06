-- Prove2me | Theorems.hex_6b.hex_20.Thm_GlobalTheory_ArchSch_OrthPlane_sum_three_comm
-- name    : GlobalTheory.ArchSch.OrthPlane.sum_three_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:52:46.513458+00:00
-- url     : https://prove2.me/theorems/6b208113-c838-5c0c-b447-392e549e278b
-- title:
--   Orth Plane: sum three comm
-- statement:
--   The Orth Plane construction uses the sum three comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumThreeComm.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumThreeComm.lean#L27-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_ed.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumThreeComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
open GlobalTheory GlobalTheory.ArchSch GlobalTheory.ArchSch.OrthPlane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ArchSch.OrthPlane.sum_three_comm {A α β γ : Type} [AddCommMonoid A] [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → A) :
    ∑ j, ∑ l, ∑ m, f j l m = ∑ m, ∑ j, ∑ l, f j l m := by sorry
