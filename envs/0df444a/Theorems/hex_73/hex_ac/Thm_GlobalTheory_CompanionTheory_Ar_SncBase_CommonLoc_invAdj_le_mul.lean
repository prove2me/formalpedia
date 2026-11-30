-- Prove2me | Theorems.hex_73.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_CommonLoc_invAdj_le_mul
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.CommonLoc.invAdj_le_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:17:28.300748+00:00
-- url     : https://prove2.me/theorems/73ace96c-6c67-58b9-97f3-3c35852db7b3
-- title:
--   Common Loc: inv Adj le mul
-- statement:
--   The Common Loc construction uses the inv Adj le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationsEqualBasicOpens.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationsEqualBasicOpens.lean#L44-L51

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

theorem GlobalTheory.CompanionTheory.Ar.SncBase.CommonLoc.invAdj_le_mul {A : Subalgebra ℚ Ω} {g s : Ω} (hs : s ∈ A) (h0 : g * s ≠ 0) :
    invAdj A g ≤ invAdj A (g * s) := by sorry
