-- Prove2me | Theorems.hex_d3.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_mem_iff_mul_pow
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.mem_iff_mul_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:00:15.91917+00:00
-- url     : https://prove2.me/theorems/d3eb5347-1e68-5f0c-a5b0-54f5e7bee8fe
-- title:
--   Mdl: mem iff mul pow
-- statement:
--   The Mdl construction uses the mem iff mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UnitAtOfMulRight.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UnitAtOfMulRight.lean#L68-L79

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.mem_iff_mul_pow {A : Subalgebra ℚ Ω} {g : Ω} (hg : g ∈ A) (h0 : g ≠ 0) {q : Ideal (invAdj A g)}
    (hq : q.IsPrime) (s : invAdj A g) (k : ℕ) (t : A) (ht : (s : Ω) * g ^ k = t) :
    s ∈ q ↔ t ∈ primeUnder A g q := by sorry
