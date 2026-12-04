-- Prove2me | Theorems.hex_d4.hex_04.Thm_GlobalTheory_Pst_EnlargeCoeff_incV_mulVec
-- name    : GlobalTheory.Pst.EnlargeCoeff.incV_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:40:32.700321+00:00
-- url     : https://prove2.me/theorems/d40470de-54f7-5390-a7a2-2adbbcebc932
-- title:
--   Enlarge Coeff: inc V mul Vec
-- statement:
--   The Enlarge Coeff construction uses the inc V mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyWeilDelignePotSemistableEnlargeCoefficie.lean#L180-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyWeilDelignePotSemistableEnlargeCoefficie.lean#L180-L183

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.EnlargeCoeff
variable {l : ℕ} [Fact l.Prime] {L₁ L₂ : FinExt l} (hL : L₁.1 ≤ L₂.1) (m : ℕ)
variable {m}

theorem GlobalTheory.Pst.EnlargeCoeff.incV_mulVec (M : Matrix (Fin m) (Fin m) ↥L₁.1) (v : Fin m → ↥L₁.1) :
    incV hL m (M.mulVec v) = (M.map (IntermediateField.inclusion hL)).mulVec (incV hL m v) := by sorry
