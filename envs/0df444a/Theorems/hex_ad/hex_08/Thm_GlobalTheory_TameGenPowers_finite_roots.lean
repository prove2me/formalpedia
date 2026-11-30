-- Prove2me | Theorems.hex_ad.hex_08.Thm_GlobalTheory_TameGenPowers_finite_roots
-- name    : GlobalTheory.TameGenPowers.finite_roots
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:59:10.379409+00:00
-- url     : https://prove2.me/theorems/ad088315-acdc-59cb-a971-5f9e3babb948
-- title:
--   Tame Gen Powers: finite roots
-- statement:
--   The Tame Gen Powers construction uses the finite roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemZpowersOfTameGen.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemZpowersOfTameGen.lean#L30-L35

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.TameGenPowers
open scoped Pointwise

theorem GlobalTheory.TameGenPowers.finite_roots (K : Type) [Field K] (m : ℕ) (hm : m ≠ 0) :
    {u : Kˣ | u ^ m = 1}.Finite := by sorry
