-- Prove2me | Theorems.hex_b4.hex_02.Thm_GroundTheory_Global_hasDirichletDensity_setOf_arithFrobAt_eq
-- name    : GroundTheory.Global.hasDirichletDensity_setOf_arithFrobAt_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:20:38.369242+00:00
-- url     : https://prove2.me/theorems/b402d1f5-a70c-582a-94da-6325d034154c
-- title:
--   Global: has Dirichlet Density set Of arith Frob At eq
-- statement:
--   The Global construction uses the has Dirichlet Density set Of arith Frob At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevAbelian.lean#L87-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevAbelian.lean#L87-L125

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
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative Gal(L/K)]
attribute [local instance] galCommGroup

theorem GroundTheory.Global.hasDirichletDensity_setOf_arithFrobAt_eq (σ : Gal(L/K)) :
    {v : HeightOneSpectrum (𝓞 K) | ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal = σ}.HasDirichletDensity
      (1 / Nat.card Gal(L/K)) := by sorry
