-- Prove2me | Theorems.hex_81.hex_ae.Thm_GlobalTheory_FinOrbit_isPerp_perpSib
-- name    : GlobalTheory.FinOrbit.isPerp_perpSib
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:57:22.18289+00:00
-- url     : https://prove2.me/theorems/81ae9751-f36a-575d-87ed-b3f0c1ec8c71
-- title:
--   Fin Orbit: is Perp perp Sib
-- statement:
--   The Fin Orbit construction uses the is Perp perp Sib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerTransitiveAdelicUnitLengthVectors.lean#L239-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerTransitiveAdelicUnitLengthVectors.lean#L239-L242

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_6e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicOrthogonalStabilizerEmbedding
import Definitions.hex_45.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSplitUnitVectorOrthComplement
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDualStatement
import Definitions.hex_48.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTransitiveAdelicUnitLengthVectors
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinOrbit
variable (I : AutInst) (s : Bool) (x : Fin I.n → I.E) {m : ℕ} (A : Matrix (Fin I.n) (Fin m) I.E)

theorem GlobalTheory.FinOrbit.isPerp_perpSib (hm : m + 1 = I.n) (hx : star x ⬝ᵥ (I.J *ᵥ x) = sgn I.E s)
    (hxA : star x ᵥ* (I.J * A) = 0) (hd : (Aᴴ * I.J * A).det ≠ 0) (xf : I.Gf) (hxf : x ∈ lamX I (1, xf)) :
    IsPerp (perpSib I s x A hm hx hxA hd xf hxf) s x A xf := by sorry
