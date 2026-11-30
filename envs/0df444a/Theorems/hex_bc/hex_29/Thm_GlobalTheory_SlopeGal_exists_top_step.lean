-- Prove2me | Theorems.hex_bc.hex_29.Thm_GlobalTheory_SlopeGal_exists_top_step
-- name    : GlobalTheory.SlopeGal.exists_top_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:59:10.33316+00:00
-- url     : https://prove2.me/theorems/bc29e0cf-83f5-5fe2-9db9-64c6e2bd2e63
-- title:
--   Slope Gal: exists top step
-- statement:
--   The Slope Gal construction uses the exists top step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L20-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L20-L47

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_a0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeExtendedLatticeGaloisLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeGal
open GlobalTheory.SlopeExt
variable {R V E : Type} [Ring R] [AddCommGroup V] [Module R V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (ρ : V →+ E)

theorem GlobalTheory.SlopeGal.exists_top_step {L : Submodule R V} (hL : Formalism.HN.IsLat ρ L) (h0 : L ≠ ⊥) :
    ∃ M : Submodule R V, M ≤ L ∧ M ≠ ⊥ ∧ Formalism.HN.deg ρ M = Formalism.HN.muMax ρ L * Formalism.HN.rk ρ M ∧
      ∀ N : Submodule R V, N ≤ L → Formalism.HN.muMax ρ L * Formalism.HN.rk ρ N ≤ Formalism.HN.deg ρ N → N ≤ M := by sorry
