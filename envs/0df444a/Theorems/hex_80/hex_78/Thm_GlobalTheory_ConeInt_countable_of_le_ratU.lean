-- Prove2me | Theorems.hex_80.hex_78.Thm_GlobalTheory_ConeInt_countable_of_le_ratU
-- name    : GlobalTheory.ConeInt.countable_of_le_ratU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T23:06:52.875021+00:00
-- url     : https://prove2.me/theorems/80786e87-27cd-51a9-bee4-9147d0076fec
-- title:
--   Cone Int: countable of le rat U
-- statement:
--   The Cone Int construction uses the countable of le rat U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondConfigurationArchimedeanIdentity.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondConfigurationArchimedeanIdentity.lean#L30-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleConfigBThetaIntegralStatement
import Definitions.hex_92.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleConfigBThetaUnfoldingStatement
import Definitions.hex_1d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationArchimedeanIdentity
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.ConeInt

theorem GlobalTheory.ConeInt.countable_of_le_ratU {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (Q : Subgroup (UA σ J)) (hQ : ∀ q ∈ Q, q ∈ ratU σ J) : Countable Q := by sorry
