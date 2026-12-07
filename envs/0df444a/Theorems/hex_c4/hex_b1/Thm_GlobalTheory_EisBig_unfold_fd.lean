-- Prove2me | Theorems.hex_c4.hex_b1.Thm_GlobalTheory_EisBig_unfold_fd
-- name    : GlobalTheory.EisBig.unfold_fd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:06:02.222307+00:00
-- url     : https://prove2.me/theorems/c4b1f69f-6da9-5ae2-a2e7-7f9ed1fc67ce
-- title:
--   Eis Big: unfold fd
-- statement:
--   The Eis Big construction uses the unfold fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinConstantTermFormula.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinConstantTermFormula.lean#L20-L36

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_1b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointSwappingFirstColumnsStatement
import Definitions.hex_63.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightInvariantUnderStabilizerStatement
import Definitions.hex_51.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BruhatCellRationalDecompositionStatement
import Definitions.hex_f9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerTrivialStatement
import Definitions.hex_76.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerDoubleCosetStatement
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisBig
open GlobalTheory.EisCT

theorem GlobalTheory.EisBig.unfold_fd {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N] (Γ : Subgroup N) [Countable Γ] (μ : Measure N) [μ.IsHaarMeasure] (𝓕 : Set N)
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (Φ : N → ℂ) (hΦ : Integrable Φ μ) :
    IntegrableOn (fun u => ∑' γ : Γ, Φ (γ.1 * u)) 𝓕 μ ∧ ∫ u in 𝓕, ∑' γ : Γ, Φ (γ.1 * u) ∂μ = ∫ u, Φ u ∂μ := by sorry
