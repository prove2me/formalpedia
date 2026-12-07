-- Prove2me | Theorems.hex_bf.hex_9d.Thm_P2M_GlobalTheory_IsoPhaseNonzero_hA_smul_right__a5df8c54b95c
-- name    : P2M_GlobalTheory_IsoPhaseNonzero_hA_smul_right__a5df8c54b95c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:15:17.216941+00:00
-- url     : https://prove2.me/theorems/bf9d529b-b0b5-5c64-ae56-0a0e0690700b
-- title:
--   P2 M Global Theory Iso Phase Nonzero h A smul right  a5df8c54b95c: P2 M Global Theory Iso Phase Nonzero h A smul right  a5df8c54b95c
-- statement:
--   The P2 M Global Theory Iso Phase Nonzero h A smul right  a5df8c54b95c construction uses the P2 M Global Theory Iso Phase Nonzero h A smul right  a5df8c54b95c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseNontrivialCharacter.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseNontrivialCharacter.lean#L22-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_e7.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharExistsNeOne
import Definitions.hex_42.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseNontrivialCharacter
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
noncomputable section
open GlobalTheory GlobalTheory.IsoPhaseNonzero
open GlobalTheory.UnipMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_IsoPhaseNonzero_hA_smul_right__a5df8c54b95c (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a : AE F E) (v w : Fin n → AE F E) :
    hA σ J v (a • w) = cA σ a * hA σ J v w := by sorry

alias «GlobalTheory».«IsoPhaseNonzero».«hA_smul_right'» := P2M_GlobalTheory_IsoPhaseNonzero_hA_smul_right__a5df8c54b95c
