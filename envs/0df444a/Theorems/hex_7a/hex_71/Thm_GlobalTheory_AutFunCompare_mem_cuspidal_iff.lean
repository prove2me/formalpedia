-- Prove2me | Theorems.hex_7a.hex_71.Thm_GlobalTheory_AutFunCompare_mem_cuspidal_iff
-- name    : GlobalTheory.AutFunCompare.mem_cuspidal_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:28:29.29249+00:00
-- url     : https://prove2.me/theorems/7a710fdb-a062-5983-98e6-9444e9fed481
-- title:
--   Aut Fun Compare: mem cuspidal iff
-- statement:
--   The Aut Fun Compare construction uses the mem cuspidal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsCuspFunIffConstTerm.lean#L617-L624
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsCuspFunIffConstTerm.lean#L617-L624

import Mathlib
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompactStatement
import Definitions.hex_38.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletionStatement
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubringStatement
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.TH Formalism.L2.Theta
variable {D : D7} (V : HSp D)

theorem GlobalTheory.AutFunCompare.mem_cuspidal_iff (φ : Formalism.L2.Theta.GA D V → ℂ) : φ ∈ cuspidal D.sp.cm V ↔ IsCuspFun V φ ∧
    ∀ W, IsIsotropic V W → ∀ μ : Measure (unipRad D.sp.cm V (AF D.host.F) W), μ.IsHaarMeasure →
      ∀ 𝓕, IsFundamentalDomain (unipRat D.sp.cm V W) 𝓕 μ → ∀ g : Formalism.L2.Theta.GA D V,
        IntegrableOn (fun n : unipRad D.sp.cm V (AF D.host.F) W => φ (n.1 * g)) 𝓕 μ := by sorry
