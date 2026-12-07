-- Prove2me | Theorems.hex_b8.hex_57.Thm_GlobalTheory_ArchSch_trAE_trace_dual
-- name    : GlobalTheory.ArchSch.trAE_trace_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:27:14.533251+00:00
-- url     : https://prove2.me/theorems/b85740b0-16fd-5266-bbb8-b791455b9755
-- title:
--   Arch Sch: tr AE trace dual
-- statement:
--   The Arch Sch construction uses the tr AE trace dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrAEMixedNondeg.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrAEMixedNondeg.lean#L67-L80

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_d0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrAEMixedNondeg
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
noncomputable section
open GlobalTheory GlobalTheory.ArchSch

theorem GlobalTheory.ArchSch.trAE_trace_dual {F E A ι : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] [CommRing A] [Algebra F A] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    (β : A ⊗[F] E) (j : ι) :
    Algebra.trace A (A ⊗[F] E) (β * (1 ⊗ₜ[F] b.traceDual j)) = (Algebra.TensorProduct.basis A b).repr β j := by sorry
