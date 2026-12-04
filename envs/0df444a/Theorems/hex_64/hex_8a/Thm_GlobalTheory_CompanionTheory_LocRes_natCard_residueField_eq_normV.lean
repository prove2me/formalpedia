-- Prove2me | Theorems.hex_64.hex_8a.Thm_GlobalTheory_CompanionTheory_LocRes_natCard_residueField_eq_normV
-- name    : GlobalTheory.CompanionTheory.LocRes.natCard_residueField_eq_normV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:16:56.286805+00:00
-- url     : https://prove2.me/theorems/648a947d-c35d-5658-97e0-48bd29b7e68b
-- title:
--   Loc Res: nat Card residue Field eq norm V
-- statement:
--   The Loc Res construction uses the nat Card residue Field eq norm V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResidueFieldCardEqNorm.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResidueFieldCardEqNorm.lean#L10-L15

import Mathlib
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_6f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueFieldCardEqNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocRes

theorem GlobalTheory.CompanionTheory.LocRes.natCard_residueField_eq_normV : ∀ (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)), Nat.card 𝓀[v.adicCompletion F] = normV v := by sorry
