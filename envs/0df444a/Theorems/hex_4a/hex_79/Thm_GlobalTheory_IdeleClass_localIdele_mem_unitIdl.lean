-- Prove2me | Theorems.hex_4a.hex_79.Thm_GlobalTheory_IdeleClass_localIdele_mem_unitIdl
-- name    : GlobalTheory.IdeleClass.localIdele_mem_unitIdl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:54:25.892803+00:00
-- url     : https://prove2.me/theorems/4a797cfa-e3ae-4965-bd84-ea7e5c1b9cfe
-- title:
--   Idele Class: local Idele mem unit Idl
-- statement:
--   The Idele Class construction uses the local Idele mem unit Idl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdeleClassGroupHomOpenKernel.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdeleClassGroupHomOpenKernel.lean#L62-L70

import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_f2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdeleClassGroupHomOpenKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IdeleClass
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.IdeleClass.localIdele_mem_unitIdl (v : HeightOneSpectrum (𝓞 E)) (x : (v.adicCompletion E)ˣ)
    (hx : IsUnitAt v x) : localIdele E v x ∈ GlobalTheory.Mem.Chr.unitIdl E := by sorry
