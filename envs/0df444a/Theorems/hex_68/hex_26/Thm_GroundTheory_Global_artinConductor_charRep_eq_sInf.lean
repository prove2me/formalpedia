-- Prove2me | Theorems.hex_68.hex_26.Thm_GroundTheory_Global_artinConductor_charRep_eq_sInf
-- name    : GroundTheory.Global.artinConductor_charRep_eq_sInf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:51:10.16558+00:00
-- url     : https://prove2.me/theorems/682621ac-e945-59c4-ad74-77cc50dbde7a
-- title:
--   Global: artin Conductor char Rep eq s Inf
-- statement:
--   The Global construction uses the artin Conductor char Rep eq s Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorOneDim.lean#L23-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorOneDim.lean#L23-L59

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_bc.hex_25.Def_GroundTheory_LocalFields_ArtinConductorMax
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
open IdeleGroup
variable {k M : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra k M] [ValuativeExtension k M] [FiniteDimensional k M] [IsGalois k M]

theorem GroundTheory.Global.artinConductor_charRep_eq_sInf (ψ : (M ≃ₐ[k] M) →* ℂˣ) (hψ : Function.Injective ψ) :
    artinConductor (charRep ψ) =
      (sInf {n : ℕ | unitFiltrationUnits k n ≤ (normUnits k M).range} : ℕ) := by sorry
