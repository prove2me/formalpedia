-- Prove2me | Theorems.hex_7e.hex_a5.Thm_UpperTheory_V_LDataCardLeFinrank_H0_scalRep_inv_pow_eq_twistInv
-- name    : UpperTheory.V.LDataCardLeFinrank.H0_scalRep_inv_pow_eq_twistInv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:30:36.840972+00:00
-- url     : https://prove2.me/theorems/7ea5df09-d723-47d9-83a6-5755c8b0af39
-- title:
--   LData Card Le Finrank: H0 scal Rep inv pow eq twist Inv
-- statement:
--   The LData Card Le Finrank construction uses the H0 scal Rep inv pow eq twist Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/GaloisCohomologyLength/H0ScalRepInvPowEqTwistInv.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/GaloisCohomologyLength/H0ScalRepInvPowEqTwistInv.lean#L23-L35

import Mathlib
import Definitions.hex_2a.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_LevelInertiaLeLevelDec
import Definitions.hex_d3.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_H0ScalRepInvPowEqTwistInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank

theorem UpperTheory.V.LDataCardLeFinrank.H0_scalRep_inv_pow_eq_twistInv :
    ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] (ψ : Γ →* ℤ_[l]ˣ) (e : ℤ), H0 (scalRep (QZ l) (ψ ^ (-e))) = KStar.TotallyRealRoots.twistInv l (QZ l) ψ.range e.natAbs := by sorry
