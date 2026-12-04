-- Prove2me | Theorems.hex_64.hex_ac.Thm_GlobalTheory_CoefSpace_inner_HV
-- name    : GlobalTheory.CoefSpace.inner_HV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:58:49.082931+00:00
-- url     : https://prove2.me/theorems/64ac27dd-003e-5fdc-b3ec-cf34139e286d
-- title:
--   Coef Space: inner HV
-- statement:
--   The Coef Space construction uses the inner HV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousActP.lean#L151-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousActP.lean#L151-L151

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_ed.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefSpace
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open scoped ComplexOrder InnerProductSpace
variable {ι : Type} [Fintype ι] {n : ℕ}
variable (lam : ι → DomWeight n) (B : ι → GL (Fin n) ℂ)

theorem GlobalTheory.CoefSpace.inner_HV (x y : HV lam B) : inner ℂ x y = pairK lam (gramOf B) x y := by sorry
