-- Prove2me | Theorems.hex_4c.hex_fd.Thm_GlobalTheory_Ord2_Rec_norm_natCast_l
-- name    : GlobalTheory.Ord2.Rec.norm_natCast_l
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:35:35.18327+00:00
-- url     : https://prove2.me/theorems/4cfd0aeb-1c43-51c7-9188-11d68521b21d
-- title:
--   Rec: norm nat Cast l
-- statement:
--   The Rec construction uses the norm nat Cast l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L89-L91

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_c9.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormLeOneOfIntegralInt
import Definitions.hex_9f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsQuotientMapToGSProd
import Theorems.hex_6f.hex_ec.Thm_GlobalTheory_UnramValue_norm_natCast_l

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Rec
variable {l : ℕ} [Fact l.Prime] {c : Coef l}

theorem GlobalTheory.Ord2.Rec.norm_natCast_l : ‖((l : ℕ) : Qbar l)‖ = (l : ℝ)⁻¹ := by sorry
