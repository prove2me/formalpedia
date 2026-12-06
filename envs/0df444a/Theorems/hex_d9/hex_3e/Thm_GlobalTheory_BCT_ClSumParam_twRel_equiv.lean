-- Prove2me | Theorems.hex_d9.hex_3e.Thm_GlobalTheory_BCT_ClSumParam_twRel_equiv
-- name    : GlobalTheory.BCT.ClSumParam.twRel_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:10.212955+00:00
-- url     : https://prove2.me/theorems/d93e5651-cb09-5cac-b93f-d2557597bd1e
-- title:
--   Cl Sum Param: tw Rel equiv
-- statement:
--   The Cl Sum Param construction uses the tw Rel equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTwistedOrbitalIntegralsEqFinsumParametrised.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTwistedOrbitalIntegralsEqFinsumParametrised.lean#L14-L19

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

theorem GlobalTheory.BCT.ClSumParam.twRel_equiv (θ : G →* G) : Equivalence fun x y : G => ∃ g, y = g⁻¹ * x * θ g := by sorry
