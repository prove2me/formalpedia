-- Prove2me | Theorems.hex_73.hex_65.Thm_GroundTheory_Automorphic_HermitianForm_algebraMap_detUnit
-- name    : GroundTheory.Automorphic.HermitianForm.algebraMap_detUnit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T01:15:49.8628+00:00
-- url     : https://prove2.me/theorems/73652223-21e1-4a4c-b034-307a04bdd706
-- title:
--   Hermitian Form: algebra Map det Unit
-- statement:
--   The Hermitian Form construction uses the algebra Map det Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianDisc.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianDisc.lean#L41-L43

import Mathlib
import Definitions.hex_b1.hex_51.Def_GroundTheory_AutomorphicForms_HermitianWitt
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_42.hex_bc.Def_GroundTheory_AutomorphicForms_HermitianDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix GroundTheory.LocalField
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {V V' : Type*} [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V']
open GroundTheory.Automorphic.HermitianForm
variable [Algebra.IsSeparable F E]

theorem GroundTheory.Automorphic.HermitianForm.algebraMap_detUnit (h : HermitianForm F E V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι E V) : algebraMap F E (h.detUnit b) = (gram h.toSesq b).det := by sorry
