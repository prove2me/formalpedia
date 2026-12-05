-- Prove2me | Theorems.hex_8b.hex_80.Thm_GlobalTheory_PoissonReindex_mem_schA_reidx
-- name    : GlobalTheory.PoissonReindex.mem_schA_reidx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:25:35.838026+00:00
-- url     : https://prove2.me/theorems/8b802822-99b3-5740-a13e-1d74c3468470
-- title:
--   Poisson Reindex: mem sch A reidx
-- statement:
--   The Poisson Reindex construction uses the mem sch A reidx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicPoissonSummationAnyHaar.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicPoissonSummationAnyHaar.lean#L41-L49

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PoissonSummationAdelicTuples
import Definitions.hex_7b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsArchimedeanExponentsAdeleCharacter
import Definitions.hex_82.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAdelesHaarMeasureCovolumeOne
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_a4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPoissonSummationAnyHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
open GlobalTheory GlobalTheory.PoissonReindex
open GlobalTheory.SWQ
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.PoissonReindex.mem_schA_reidx {κ ι : Type} [Fintype κ] [Fintype ι] (e : κ ≃ ι) {Φ : (κ → AF F) → ℂ}
    (hΦ : Φ ∈ schA F κ) : (fun u => Φ (reidx e u)) ∈ schA F ι := by sorry
