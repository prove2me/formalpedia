-- Prove2me | Theorems.hex_61.hex_f6.Thm_GlobalTheory_ThetaRightInv_measurePreserving_mul_right_of_fundDom
-- name    : GlobalTheory.ThetaRightInv.measurePreserving_mul_right_of_fundDom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:39.25596+00:00
-- url     : https://prove2.me/theorems/61f6a3d0-7186-57c2-9c4a-d286707034e2
-- title:
--   Theta Right Inv: measure Preserving mul right of fund Dom
-- statement:
--   The Theta Right Inv construction uses the measure Preserving mul right of fund Dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualThetaLiftLeftInvariant.lean#L15-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualThetaLiftLeftInvariant.lean#L15-L39

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_b9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRightOfMem
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_eb.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualThetaLiftLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThetaRightInv

theorem GlobalTheory.ThetaRightInv.measurePreserving_mul_right_of_fundDom {Gr : Type} [Group Gr] [TopologicalSpace Gr] [IsTopologicalGroup Gr]
    [LocallyCompactSpace Gr] [SecondCountableTopology Gr] [MeasurableSpace Gr] [BorelSpace Gr] (μ : Measure Gr)
    [μ.IsHaarMeasure] (Γ : Subgroup Gr) [Countable Γ] (𝓕 : Set Gr) (h𝓕 : IsFundamentalDomain Γ 𝓕 μ)
    (htop : μ 𝓕 ≠ ⊤) (g : Gr) : MeasurePreserving (· * g) μ μ := by sorry
