-- Prove2me | Theorems.hex_5c.hex_62.Thm_UpperTheory_V_Pa_exists_ncard_annihilated_cocycles_le_coboundaries_mul
-- name    : UpperTheory.V.Pa.exists_ncard_annihilated_cocycles_le_coboundaries_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:47:55.940661+00:00
-- url     : https://prove2.me/theorems/5c62cdb9-004a-55f2-8874-91b5bf55cc0e
-- title:
--   Pa: exists ncard annihilated cocycles le coboundaries mul
-- statement:
--   The Pa construction uses the exists ncard annihilated cocycles le coboundaries mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/EpsilonEtaMatrices/ExistsNcardAnnihilatedCocyclesLeCoboundariesMul.lean#L349-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/EpsilonEtaMatrices/ExistsNcardAnnihilatedCocyclesLeCoboundariesMul.lean#L349-L430

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_1d.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_SolCnt
import Definitions.hex_b3.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_FinTwLc
import Definitions.hex_e5.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_DdSumZero
import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_83.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_ExistsNcardAnnihilatedCocyclesLeCoboundariesMul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.exists_ncard_annihilated_cocycles_le_coboundaries_mul :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (n : ℕ) (x : NP G0.frame n) (k : Kap x) (q : ℕ) (sg : Fin q → G0.G₀), PhiCond G0.Γ l → (∀ j, sg j ∈ G0.frame.G') → Detects k (Set.range sg) → ∃ C : ℕ, ∀ m, {z | z ∈ TwZ k (x.Am m) ∧ ∀ j, ell k (x.Am m) (sg j) z = 0}.ncard ≤ (TwB k (x.Am m)).ncard * Nat.card x.K ^ C := by sorry
