-- Prove2me | Theorems.hex_d1.hex_2a.Thm_P2M_GlobalTheory_BesProj_eH_gram_i__804cb4184a55
-- name    : P2M_GlobalTheory_BesProj_eH_gram_i__804cb4184a55
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:49:26.818891+00:00
-- url     : https://prove2.me/theorems/d12a7200-a359-58ad-907e-cd136d6afdda
-- title:
--   P2 M Global Theory Bes Proj e H gram i  804cb4184a55: P2 M Global Theory Bes Proj e H gram i  804cb4184a55
-- statement:
--   The P2 M Global Theory Bes Proj e H gram i  804cb4184a55 construction uses the P2 M Global Theory Bes Proj e H gram i  804cb4184a55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselFlagStabilizerAnisotropicBlockExists.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselFlagStabilizerAnisotropicBlockExists.lean#L74-L77

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselFlagStabilizerAnisotropicBlockExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BesProj
variable {D : D7} {S S₀ A L : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (o : OrthDec S₀ A L)

theorem P2M_GlobalTheory_BesProj_eH_gram_i__804cb4184a55 : d.eᴴ * S.gram * d.i₀ = 0 := by sorry

alias «GlobalTheory».«BesProj».«eH_gram_i₀» := P2M_GlobalTheory_BesProj_eH_gram_i__804cb4184a55
