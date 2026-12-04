-- Prove2me | Theorems.hex_65.hex_fe.Thm_GlobalTheory_CuspRep_UnitTwist_norm_loc_eq_one
-- name    : GlobalTheory.CuspRep.UnitTwist.norm_loc_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:06:21.52542+00:00
-- url     : https://prove2.me/theorems/65fe6cbb-1a22-5f59-bcce-6e04f7216302
-- title:
--   Unit Twist: norm loc eq one
-- statement:
--   The Unit Twist construction uses the norm loc eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspRepUnitaryTwistExists.lean#L61-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspRepUnitaryTwistExists.lean#L61-L92

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_c4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRepUnitaryTwistExists
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Neutral.B1
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.UnitTwist
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CuspRep.UnitTwist.norm_loc_eq_one (χ : HChar E) {w : HeightOneSpectrum (𝓞 E)} {x : (w.adicCompletion E)ˣ}
    (hx : IsUnitAt w x) : ‖((χ.loc w x : ℂˣ) : ℂ)‖ = 1 := by sorry
