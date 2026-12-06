-- Prove2me | Theorems.hex_64.hex_16.Thm_GroundTheory_Global_finite_setOf_exists_ramificationIdx_ne_one
-- name    : GroundTheory.Global.finite_setOf_exists_ramificationIdx_ne_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:20:53.334901+00:00
-- url     : https://prove2.me/theorems/64161631-6041-557b-9a28-c6269417950e
-- title:
--   Global: finite set Of exists ramification Idx ne one
-- statement:
--   The Global construction uses the finite set Of exists ramification Idx ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevAbelian.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevAbelian.lean#L53-L60

import Mathlib
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set GroundTheory.LocalField
open scoped WithZero
open GroundTheory GroundTheory.Global
open IdeleGroup SemiLocal ValuativeRel
noncomputable section
universe u
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem GroundTheory.Global.finite_setOf_exists_ramificationIdx_ne_one :
    {v : HeightOneSpectrum (𝓞 K) | ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal ∧
      w.asIdeal.ramificationIdx (𝓞 K) ≠ 1}.Finite := by sorry
