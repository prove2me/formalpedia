-- Prove2me | Theorems.hex_d2.hex_e4.Thm_GlobalTheory_Cusp_IsoFlag_mem_unip_adelic
-- name    : GlobalTheory.Cusp.IsoFlag.mem_unip_adelic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:14:34.157229+00:00
-- url     : https://prove2.me/theorems/d2e4305e-d4f6-573b-af1e-ed23990d4c71
-- title:
--   Iso Flag: mem unip adelic
-- statement:
--   The Iso Flag construction uses the mem unip adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L572-L576
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L572-L576

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open GlobalTheory.Cusp.IsoFlag
variable {V : HSpace E} (𝔉 : IsoFlag V)
open GlobalTheory.AdelicU
variable (hc : CMData F E)
variable {𝔉 hc} {g : GAd hc.sig V.gram}

theorem GlobalTheory.Cusp.IsoFlag.mem_unip_adelic : g ∈ 𝔉.unip hc (AF F) ↔ (∀ w, projArch hc.sig V.gram w g ∈ 𝔉.unip hc w.Completion) ∧
    ∀ v, proj hc.sig V.gram v g ∈ 𝔉.unip hc (Fv F v) := by sorry
