-- Prove2me | Theorems.hex_c0.hex_91.Thm_UpperTheory_Reformulated_B_LatticePowerSmul_exists_pow_smul_mem_lattice_alt
-- name    : UpperTheory.Reformulated.B.LatticePowerSmul.exists_pow_smul_mem_lattice_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:06.627824+00:00
-- url     : https://prove2.me/theorems/c091c58e-ea7b-5e6c-ab13-7b90c75f4bb3
-- title:
--   Lattice Power Smul: exists pow smul mem lattice alt
-- statement:
--   The Lattice Power Smul construction uses the exists pow smul mem lattice alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LatticePowerSmul.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LatticePowerSmul.lean#L8-L13

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_6b.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsPowSmulMemAlt
import Definitions.hex_2a.hex_f7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LatticePowerSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.LatticePowerSmul.exists_pow_smul_mem_lattice_alt :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] (LL : Formalism.BasicNotions.Loc.FinExt l) (T : GlobalTheory.BKGal.QLat LL) (v : T.V),
      ∃ (n : ℕ), (↑l : ↥(↑LL : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l))) ^ n • v ∈ T.L.T := by sorry
