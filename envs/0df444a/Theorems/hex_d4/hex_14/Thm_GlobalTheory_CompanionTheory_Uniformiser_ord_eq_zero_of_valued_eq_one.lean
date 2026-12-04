-- Prove2me | Theorems.hex_d4.hex_14.Thm_GlobalTheory_CompanionTheory_Uniformiser_ord_eq_zero_of_valued_eq_one
-- name    : GlobalTheory.CompanionTheory.Uniformiser.ord_eq_zero_of_valued_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:15:37.11993+00:00
-- url     : https://prove2.me/theorems/d4143164-d87d-5208-b93c-99b852c0a8b9
-- title:
--   Uniformiser: ord eq zero of valued eq one
-- statement:
--   The Uniformiser construction uses the ord eq zero of valued eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerRatioValuationZero.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerRatioValuationZero.lean#L29-L36

import Mathlib
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_17.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerRatioValuationZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Uniformiser

theorem GlobalTheory.CompanionTheory.Uniformiser.ord_eq_zero_of_valued_eq_one {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x : v.adicCompletion F} (hx : Valued.v x = 1) :
    GroundTheory.LocalField.ord x = 0 := by sorry
