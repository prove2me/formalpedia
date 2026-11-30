-- Prove2me | Theorems.hex_d7.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_CommonLoc_not_mem_of_unit
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.CommonLoc.not_mem_of_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:26:29.533354+00:00
-- url     : https://prove2.me/theorems/d77a5a84-4d53-561f-94c9-e7ecd8ae84c6
-- title:
--   Common Loc: not mem of unit
-- statement:
--   The Common Loc construction uses the not mem of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationsEqualBasicOpens.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationsEqualBasicOpens.lean#L27-L36

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Definitions.hex_c9.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationsEqualBasicOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.CommonLoc
open Mdl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.CompanionTheory.Ar.SncBase.CommonLoc.not_mem_of_unit {A : Subalgebra ℚ Ω} {q : Ideal A} {R : Subring Ω}
    (hR : IsLocAt A q R) {b : A} (h0 : (b : Ω) ≠ 0) (hi : (b : Ω)⁻¹ ∈ R) : b ∉ q := by sorry
