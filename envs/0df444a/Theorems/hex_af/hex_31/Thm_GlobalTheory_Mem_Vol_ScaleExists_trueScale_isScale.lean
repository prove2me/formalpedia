-- Prove2me | Theorems.hex_af.hex_31.Thm_GlobalTheory_Mem_Vol_ScaleExists_trueScale_isScale
-- name    : GlobalTheory.Mem.Vol.ScaleExists.trueScale_isScale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:57:57.744949+00:00
-- url     : https://prove2.me/theorems/af3142ec-e45e-5392-8e3e-256cdf3772cd
-- title:
--   Scale Exists: true Scale is Scale
-- statement:
--   The Scale Exists construction uses the true Scale is Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueScaleIsScale.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueScaleIsScale.lean#L9-L10

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Definitions.hex_07.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueScaleIsScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Vol GlobalTheory.Mem.Vol.ScaleExists

theorem GlobalTheory.Mem.Vol.ScaleExists.trueScale_isScale : ∀ cd : CDHaar, CdScaleIs cd (trueScale cd) := by sorry
