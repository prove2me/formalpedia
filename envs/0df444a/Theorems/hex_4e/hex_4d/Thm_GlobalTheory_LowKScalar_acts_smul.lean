-- Prove2me | Theorems.hex_4e.hex_4d.Thm_GlobalTheory_LowKScalar_acts_smul
-- name    : GlobalTheory.LowKScalar.acts_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:18:36.520505+00:00
-- url     : https://prove2.me/theorems/4e4dadcf-2f1f-535a-ad78-3689048aa90c
-- title:
--   Low KScalar: acts smul
-- statement:
--   The Low KScalar construction uses the acts smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowPartEndomorphismScalar.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowPartEndomorphismScalar.lean#L21-L36

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartFiniteDimensionalStatement
import Definitions.hex_68.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartInvariantSubmoduleDenseStatement
import Definitions.hex_3b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartPreservedByEquivariantStatement
import Definitions.hex_c4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartEndomorphismScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LowKScalar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LowKScalar.acts_smul {R κ : Type} [Zero R] [Fintype κ] (ev : AF F → R)
    (A : Module.End ℂ ((κ → AF F) → ℂ)) {φ φ₁ : (κ → R) → ℂ} (h : Acts ev A φ φ₁) (c : ℂ) :
    Acts ev A (c • φ) (c • φ₁) := by sorry
