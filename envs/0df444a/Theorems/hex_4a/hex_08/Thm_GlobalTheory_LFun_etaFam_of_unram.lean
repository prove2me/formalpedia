-- Prove2me | Theorems.hex_4a.hex_08.Thm_GlobalTheory_LFun_etaFam_of_unram
-- name    : GlobalTheory.LFun.etaFam_of_unram
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:49:00.890438+00:00
-- url     : https://prove2.me/theorems/4a08f087-2c2e-46d9-b91b-b95d6f90a80e
-- title:
--   LFun: eta Fam of unram
-- statement:
--   The LFun construction uses the eta Fam of unram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L410-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L410-L411

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Formalism.MainNotions.SchurIrreducible

theorem GlobalTheory.LFun.etaFam_of_unram {v : HeightOneSpectrum (𝓞 F)} (h : IsUnram (E := E) v) (k : ℕ) :
    etaFam E k v = {etaU E v ^ k} := by sorry
