-- Prove2me | Theorems.hex_cb.hex_75.Thm_GlobalTheory_Cusp_IsoFlag_emb_mem_unip
-- name    : GlobalTheory.Cusp.IsoFlag.emb_mem_unip
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:14:28.364436+00:00
-- url     : https://prove2.me/theorems/cb751c96-8272-5e31-a9d8-beb6a6547908
-- title:
--   Iso Flag: emb mem unip
-- statement:
--   The Iso Flag construction uses the emb mem unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L578-L583
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L578-L583

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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

theorem GlobalTheory.Cusp.IsoFlag.emb_mem_unip {v : HeightOneSpectrum (𝓞 F)} {x : GLoc hc.sig V.gram v} :
    emb hc.sig V.gram v x ∈ 𝔉.unip hc (AF F) ↔ x ∈ 𝔉.unip hc (Fv F v) := by sorry
