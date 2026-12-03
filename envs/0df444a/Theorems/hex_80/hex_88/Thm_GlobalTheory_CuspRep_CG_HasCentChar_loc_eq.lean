-- Prove2me | Theorems.hex_80.hex_88.Thm_GlobalTheory_CuspRep_CG_HasCentChar_loc_eq
-- name    : GlobalTheory.CuspRep.CG.HasCentChar.loc_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:38:52.820528+00:00
-- url     : https://prove2.me/theorems/8088880c-0ccb-5a32-8859-75b4dff0ffc5
-- title:
--   Has Cent Char: loc eq
-- statement:
--   The Has Cent Char construction uses the loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/StrongMultiplicityOne.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/StrongMultiplicityOne.lean#L91-L98

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.LFun
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.CuspRep.CG

theorem GlobalTheory.CuspRep.CG.HasCentChar.loc_eq {π : CG E a} {ω ω' : HChar E} (h : π.HasCentChar ω) (h' : π.HasCentChar ω')
    (w : HeightOneSpectrum (𝓞 E)) : ω.val w = ω'.val w := by sorry
