-- Prove2me | Theorems.hex_cc.hex_02.Thm_GlobalTheory_SchADecomp_exists_nsmul_mem
-- name    : GlobalTheory.SchADecomp.exists_nsmul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:08.379389+00:00
-- url     : https://prove2.me/theorems/cc02c02c-03d6-5a4f-aa98-b1e49f7ac174
-- title:
--   Sch ADecomp: exists nsmul mem
-- statement:
--   The Sch ADecomp construction uses the exists nsmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFinitePureTensors.lean#L108-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFinitePureTensors.lean#L108-L117

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_6e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqFinsetSumPureTensorCosetIndicator
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Theorems.hex_7d.hex_30.Thm_GlobalTheory_NatMulIntegralNsmul_exists_nsmul_mem
import Theorems.hex_8f.hex_9c.Thm_GlobalTheory_NormSum_RatExtend_exists_nsmul_mem
import Theorems.hex_fa.hex_2a.Thm_GlobalTheory_SplitScalar_exists_nsmul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchADecomp
open Topology Filter
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SchADecomp.exists_nsmul_mem (κ : Type) [Fintype κ] (M : AddSubgroup (κ → FiniteAdeleRing (𝓞 F) F))
    (hM : IsOpen (M : Set (κ → FiniteAdeleRing (𝓞 F) F))) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ a ∈ intP F κ, N • a ∈ M := by sorry
