-- Prove2me | Theorems.hex_bc.hex_d4.Thm_GlobalTheory_ArchSch_trace_evI_darboux
-- name    : GlobalTheory.ArchSch.trace_evI_darboux
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:36:11.254266+00:00
-- url     : https://prove2.me/theorems/bcd4c28e-7519-54d9-a76c-d658be3d6f76
-- title:
--   Arch Sch: trace ev I darboux
-- statement:
--   The Arch Sch construction uses the trace ev I darboux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceEvIDarboux.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceEvIDarboux.lean#L12-L27

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_66.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEvIDarboux
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.ArchSch

theorem GlobalTheory.ArchSch.trace_evI_darboux : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {V : Type} [AddCommGroup V] [Module (AF F) V]
    {B : V → V → AF F} (d : Darboux B κ) (w w' : V),
    Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (evI F (B w w')) =
      trP F κ (arch F (d.e w).1) (arch F (d.e w').2) - trP F κ (arch F (d.e w').1) (arch F (d.e w).2) := by sorry
