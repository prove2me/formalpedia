-- Prove2me | Theorems.hex_a6.hex_06.Thm_GroundTheory_Global_Elliptic_charP_residueField_localizationAt
-- name    : GroundTheory.Global.Elliptic.charP_residueField_localizationAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:59:17.79283+00:00
-- url     : https://prove2.me/theorems/a60687f0-7306-5383-b1e0-29e090ec7c86
-- title:
--   Elliptic: char P residue Field localization At
-- statement:
--   The Elliptic construction uses the char P residue Field localization At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/FrobeniusAtPrimes.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/FrobeniusAtPrimes.lean#L27-L33

import Mathlib
import Definitions.hex_34.hex_0f.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesIsogeny
import Definitions.hex_e8.hex_e9.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesLocal
import Definitions.hex_6b.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_BadPrimesFinite
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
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
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain IsLocalRing Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {L : Type*} [Field L] [NumberField L] (𝔓 : HeightOneSpectrum (𝓞 L))

theorem GroundTheory.Global.Elliptic.charP_residueField_localizationAt {p : ℕ} (hp : p.Prime) (hmem : (p : 𝓞 L) ∈ 𝔓.asIdeal) :
    CharP (ResidueField (localizationAt L 𝔓)) p := by sorry
