-- Prove2me | Theorems.hex_cf.hex_ee.Thm_GlobalTheory_ModulNorm_absNorm_le_sq_of_under
-- name    : GlobalTheory.ModulNorm.absNorm_le_sq_of_under
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:27:59.361109+00:00
-- url     : https://prove2.me/theorems/cfeef088-9474-5a6d-9d32-0a1286b44a0a
-- title:
--   Modul Norm: abs Norm le sq of under
-- statement:
--   The Modul Norm construction uses the abs Norm le sq of under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormGridModulusLeExpDepthLogNormSum.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormGridModulusLeExpDepthLogNormSum.lean#L18-L27

import Definitions.hex_43.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HBdNonneg
import Definitions.hex_4c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormGridModulusLeExpDepthLogNormSum
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
noncomputable section
open GlobalTheory GlobalTheory.ModulNorm
open GlobalTheory.SumSize

theorem GlobalTheory.ModulNorm.absNorm_le_sq_of_under {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (h2 : Module.finrank F E = 2) (P : HeightOneSpectrum (𝓞 E)) :
    Ideal.absNorm P.asIdeal ≤ Ideal.absNorm (P.under (𝓞 F)).asIdeal ^ 2 := by sorry
