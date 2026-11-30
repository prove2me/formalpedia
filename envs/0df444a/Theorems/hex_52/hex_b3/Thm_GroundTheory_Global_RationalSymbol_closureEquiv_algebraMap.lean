-- Prove2me | Theorems.hex_52.hex_b3.Thm_GroundTheory_Global_RationalSymbol_closureEquiv_algebraMap
-- name    : GroundTheory.Global.RationalSymbol.closureEquiv_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:28:39.50313+00:00
-- url     : https://prove2.me/theorems/52b382e0-bbe8-553f-9ac6-4f1b32ef5dd1
-- title:
--   Rational Symbol: closure Equiv algebra Map
-- statement:
--   The Rational Symbol construction uses the closure Equiv algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L34-L37

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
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
open IsDedekindDomain NumberField
noncomputable section
open GroundTheory.Global.RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ))

theorem GroundTheory.Global.RationalSymbol.closureEquiv_algebraMap (x : v.adicCompletion ℚ) :
    closureEquiv v (algebraMap _ (AlgebraicClosure (v.adicCompletion ℚ)) x) =
      algebraMap ℚ_[prime v] (AlgebraicClosure ℚ_[prime v]) (padicRingEquiv v x) := by sorry
