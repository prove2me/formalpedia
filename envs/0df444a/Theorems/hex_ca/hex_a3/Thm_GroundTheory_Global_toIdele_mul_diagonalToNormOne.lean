-- Prove2me | Theorems.hex_ca.hex_a3.Thm_GroundTheory_Global_toIdele_mul_diagonalToNormOne
-- name    : GroundTheory.Global.toIdele_mul_diagonalToNormOne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:53:51.066813+00:00
-- url     : https://prove2.me/theorems/caa39f50-5d04-5e5f-a574-9335d23f15d8
-- title:
--   Global: to Idele mul diagonal To Norm One
-- statement:
--   The Global construction uses the to Idele mul diagonal To Norm One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L133-L136

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.toIdele_mul_diagonalToNormOne (χ : HeckeCharacter K) (ξ : Kˣ) (u : normOneSubgroup K) :
    (χ.toIdele ((u * diagonalToNormOne K ξ : normOneSubgroup K) : IdeleGroup K) : ℂ) =
      χ.toIdele (u : IdeleGroup K) := by sorry
