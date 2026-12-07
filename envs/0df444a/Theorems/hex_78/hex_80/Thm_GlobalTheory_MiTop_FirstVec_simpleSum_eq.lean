-- Prove2me | Theorems.hex_78.hex_80.Thm_GlobalTheory_MiTop_FirstVec_simpleSum_eq
-- name    : GlobalTheory.MiTop.FirstVec.simpleSum_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:07:17.564408+00:00
-- url     : https://prove2.me/theorems/78808457-bb24-5742-b72a-9f898f867c51
-- title:
--   First Vec: simple Sum eq
-- statement:
--   The First Vec construction uses the simple Sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L119-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L119-L122

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
import Theorems.hex_7d.hex_ae.Thm_GlobalTheory_MixPer_simpleSum_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.FirstVec
variable {D : D7} {S S₀ S₁ : HSp D} {ρ : ℕ} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.MiTop.FirstVec.simpleSum_eq (d : HypDec S S₀ ρ) (z : Fin S₀.rank → D.host.E) (n : GA D S) :
    simpleSum d z n = upSum (d.pX ⬝ (mt S n ⬝ d.jX)) + ell D ρ ⬝ᵥ (d.pX *ᵥ (mt S n *ᵥ (d.j0 *ᵥ ratV z))) := by sorry
