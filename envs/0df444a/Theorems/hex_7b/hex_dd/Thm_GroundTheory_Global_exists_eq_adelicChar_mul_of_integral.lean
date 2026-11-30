-- Prove2me | Theorems.hex_7b.hex_dd.Thm_GroundTheory_Global_exists_eq_adelicChar_mul_of_integral
-- name    : GroundTheory.Global.exists_eq_adelicChar_mul_of_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:44:58.811353+00:00
-- url     : https://prove2.me/theorems/7bddf526-ae21-51e3-8b84-c54737df7c4e
-- title:
--   Global: exists eq adelic Char mul of integral
-- statement:
--   The Global construction uses the exists eq adelic Char mul of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharDual.lean#L250-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharDual.lean#L250-L314

import Mathlib
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_6b.hex_41.Def_GroundTheory_GlobalFields_TateThesis_TracePairing
import Definitions.hex_6a.hex_3c.Def_GroundTheory_GlobalFields_TateThesis_ArchChars
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_82.hex_b3.Def_GroundTheory_GlobalFields_Adele_IdeleBasis
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum NumberField.mixedEmbedding Topology Filter WithZero
open scoped NumberField.AdeleRing _root_.RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.exists_eq_adelicChar_mul_of_integral (χ : AddChar 𝔸[K] Circle) (hχ : Continuous χ)
    (hK : ∀ k : K, χ (algebraMap K 𝔸[K] k) = 1)
    (hO : ∀ y ∈ integralFiniteAdeles (𝓞 K) K, χ (finiteAdeleInr y) = 1) :
    ∃ ξ : K, ∀ x : 𝔸[K], χ x = adelicChar K (algebraMap K 𝔸[K] ξ * x) := by sorry
