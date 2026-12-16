-- Prove2me | Theorems.hex_52.hex_7f.Thm_GlobalTheory_SeeSaw_SplitLat_pair_mul
-- name    : GlobalTheory.SeeSaw.SplitLat.pair_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:26:48.711716+00:00
-- url     : https://prove2.me/theorems/527f495d-42f1-54ce-bf8b-91ad3b797777
-- title:
--   Split Lat: pair mul
-- statement:
--   The Split Lat construction uses the pair mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSplitLatMonoId.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSplitLatMonoId.lean#L22-L24

import Mathlib
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_5c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevAtZ
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Definitions.hex_d8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitLatMonoId
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2f.hex_33.Thm_GlobalTheory_JetConj_pair_mul
import Theorems.hex_f0.hex_0f.Thm_GlobalTheory_LatVac_pair_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.LatPair GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.SplitLat
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ}

theorem GlobalTheory.SeeSaw.SplitLat.pair_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) D.host.E) (x y : Fin n → D.host.E) :
    star x ⬝ᵥ ((Aᴴ * B) *ᵥ y) = star (A *ᵥ x) ⬝ᵥ (B *ᵥ y) := by sorry
