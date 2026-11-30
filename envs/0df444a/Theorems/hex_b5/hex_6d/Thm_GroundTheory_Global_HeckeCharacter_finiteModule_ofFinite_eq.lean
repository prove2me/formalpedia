-- Prove2me | Theorems.hex_b5.hex_6d.Thm_GroundTheory_Global_HeckeCharacter_finiteModule_ofFinite_eq
-- name    : GroundTheory.Global.HeckeCharacter.finiteModule_ofFinite_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:07:58.408318+00:00
-- url     : https://prove2.me/theorems/b56d577c-a5f0-5ca8-8d61-02e24fc87e82
-- title:
--   Hecke Character: finite Module of Finite eq
-- statement:
--   The Hecke Character construction uses the finite Module of Finite eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFinite.lean#L331-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFinite.lean#L331-L338

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.finiteModule_ofFinite_eq {b : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hpos : ∀ v, 0 ≤ ord v (ofFinite b)) :
    finiteModule (ofFinite b) =
      ((Ideal.absNorm (idealOfExponents (ordFinsupp K (ofFinite b))) : ℝ))⁻¹ := by sorry
