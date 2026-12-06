-- Prove2me | Theorems.hex_c9.hex_d8.Thm_GlobalTheory_BCT_ClSumParam_twCl_eq_iff
-- name    : GlobalTheory.BCT.ClSumParam.twCl_eq_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:46:31.895995+00:00
-- url     : https://prove2.me/theorems/c9d845da-c6b8-5e35-954f-a48beb9aff22
-- title:
--   Cl Sum Param: tw Cl eq iff
-- statement:
--   The Cl Sum Param construction uses the tw Cl eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTwistedOrbitalIntegralsEqFinsumParametrised.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTwistedOrbitalIntegralsEqFinsumParametrised.lean#L21-L23

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTwistedOrbitalIntegralsEqFinsumParametrised
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.ClSumParam
variable {G : Type} [Group G]

theorem GlobalTheory.BCT.ClSumParam.twCl_eq_iff (θ : G →* G) (x y : G) :
    (Quot.mk _ x : TwCl θ) = Quot.mk _ y ↔ ∃ g, y = g⁻¹ * x * θ g := by sorry
