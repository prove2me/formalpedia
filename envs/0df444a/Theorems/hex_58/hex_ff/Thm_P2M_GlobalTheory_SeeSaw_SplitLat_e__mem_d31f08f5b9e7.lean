-- Prove2me | Theorems.hex_58.hex_ff.Thm_P2M_GlobalTheory_SeeSaw_SplitLat_e__mem_d31f08f5b9e7
-- name    : P2M_GlobalTheory_SeeSaw_SplitLat_e__mem_d31f08f5b9e7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T16:34:43.461456+00:00
-- url     : https://prove2.me/theorems/58ff956f-f2cd-5545-a0e7-29b801caa6ec
-- title:
--   P2 M Global Theory See Saw Split Lat e  mem d31f08f5b9e7: P2 M Global Theory See Saw Split Lat e  mem d31f08f5b9e7
-- statement:
--   The P2 M Global Theory See Saw Split Lat e  mem d31f08f5b9e7 construction uses the P2 M Global Theory See Saw Split Lat e  mem d31f08f5b9e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittDecompositionCoreProjMulCoreEqOne.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittDecompositionCoreProjMulCoreEqOne.lean#L96-L101

import Mathlib
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_5c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevAtZ
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable (d : HypDec S S₀ ρ)
variable {d} {L₀ : Lat S₀} {𝔟 : ℕ → FI D}

theorem P2M_GlobalTheory_SeeSaw_SplitLat_e__mem_d31f08f5b9e7 {w : Fin ρ → D.host.E} (hw : ∀ i : Fin ρ, w i ∈ dualC (𝔟 i)) : d.e' *ᵥ w ∈ splitL d L₀ 𝔟 := by sorry

alias «GlobalTheory».«SeeSaw».«SplitLat».«e'_mem» := P2M_GlobalTheory_SeeSaw_SplitLat_e__mem_d31f08f5b9e7
