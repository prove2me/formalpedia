-- Prove2me | Theorems.hex_6e.hex_cf.Thm_GlobalTheory_ResidueFieldAlgClosed_isAlgebraic_residueField
-- name    : GlobalTheory.ResidueFieldAlgClosed.isAlgebraic_residueField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:02:19.763953+00:00
-- url     : https://prove2.me/theorems/6ecf2f37-db97-5cd6-8bb0-24f4fafea944
-- title:
--   Residue Field Alg Closed: is Algebraic residue Field
-- statement:
--   The Residue Field Alg Closed construction uses the is Algebraic residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgClosedResidueField.lean#L29-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgClosedResidueField.lean#L29-L66

import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgClosedResidueField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResidueFieldAlgClosed
open Polynomial

theorem GlobalTheory.ResidueFieldAlgClosed.isAlgebraic_residueField {Ω : Type} [Field Ω] [CharZero Ω] (A : ValuationSubring Ω)
    (hΩ : ∀ y : Ω, IsAlgebraic ℤ y) (g : ℕ) [Fact g.Prime] [Algebra (ZMod g) (IsLocalRing.ResidueField A)] :
    Algebra.IsAlgebraic (ZMod g) (IsLocalRing.ResidueField A) := by sorry
