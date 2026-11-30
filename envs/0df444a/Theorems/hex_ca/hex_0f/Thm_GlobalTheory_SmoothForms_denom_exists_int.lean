-- Prove2me | Theorems.hex_ca.hex_0f.Thm_GlobalTheory_SmoothForms_denom_exists_int
-- name    : GlobalTheory.SmoothForms.denom_exists_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:32:03.301427+00:00
-- url     : https://prove2.me/theorems/ca0ff862-a1c6-437f-a8b5-08c460bad86e
-- title:
--   Smooth Forms: denom exists int
-- statement:
--   The Smooth Forms construction uses the denom exists int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryLatticeDenominatorHeightBoundProof.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryLatticeDenominatorHeightBoundProof.lean#L40-L48

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_c4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNatMulIsIntegral
import Definitions.hex_01.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNatMulMemRingOfIntegers
import Definitions.hex_96.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormNatCastAdicCompletionLeOne
import Definitions.hex_72.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNatMulNormLeOne
import Definitions.hex_52.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormNatCastLe
import Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulApply
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix
open NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SmoothForms

theorem GlobalTheory.SmoothForms.denom_exists_int {E : Type} [Field E] [NumberField E] (e : E) :
    ∃ k : ℕ, 0 < k ∧ ∃ r : 𝓞 E, (r : E) = k * e := by sorry
