-- Prove2me | Theorems.hex_67.hex_72.Thm_P2M_GlobalTheory_K5_Orth_p_ne_zero__2951078e827f
-- name    : P2M_GlobalTheory_K5_Orth_p_ne_zero__2951078e827f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:05:32.7888+00:00
-- url     : https://prove2.me/theorems/677208b8-f00b-5281-bbe8-b1b940d6a801
-- title:
--   P2 M Global Theory K5 Orth p ne zero  2951078e827f: P2 M Global Theory K5 Orth p ne zero  2951078e827f
-- statement:
--   The P2 M Global Theory K5 Orth p ne zero  2951078e827f construction uses the P2 M Global Theory K5 Orth p ne zero  2951078e827f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerParameterPowersOrthogonalGeometricInvariant.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerParameterPowersOrthogonalGeometricInvariant.lean#L13-L15

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_05.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowDivPrimeZpowIntegralClosureUnitStatement
import Definitions.hex_eb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricFixedMemClosureFiniteAlgZpStatement
import Definitions.hex_d6.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerParameterNotPowModMaximalIdealAdjoinAlgebraStatement
import Definitions.hex_44.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueTowerPowersLinearIndependentStatement
import Definitions.hex_5e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerParameterPowersOrthogonalGeometricInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Orth
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem P2M_GlobalTheory_K5_Orth_p_ne_zero__2951078e827f (h : IsClo p Ω) : (p : Ω) ≠ 0 := by sorry

alias «GlobalTheory».«K5».«Orth».«p_ne_zero'» := P2M_GlobalTheory_K5_Orth_p_ne_zero__2951078e827f
