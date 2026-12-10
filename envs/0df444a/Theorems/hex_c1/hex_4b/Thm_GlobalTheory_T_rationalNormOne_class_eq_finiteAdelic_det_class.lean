-- Prove2me | Theorems.hex_c1.hex_4b.Thm_GlobalTheory_T_rationalNormOne_class_eq_finiteAdelic_det_class
-- name    : GlobalTheory.T.rationalNormOne_class_eq_finiteAdelic_det_class
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T13:59:57.815195+00:00
-- url     : https://prove2.me/theorems/c14b11d7-ee5e-58b6-9ca8-586b65b1eaab
-- title:
--   T: rational Norm One class eq finite Adelic det class
-- statement:
--   The T construction uses the rational Norm One class eq finite Adelic det class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalNormOneClassEqFiniteAdelicDetClassStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalNormOneClassEqFiniteAdelicDetClassStatement.lean#L10-L11

import Mathlib
import Definitions.hex_06.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalNormOneClassEqFiniteAdelicDetClass
import Definitions.hex_fd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneFiniteAdeleDetClassOfIsDetLift
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_11.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalNormOneClassEqFiniteAdelicDetClassStatement
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_Mem_Chr_IsDelta_unitary
import Theorems.hex_88.hex_a6.Thm_GlobalTheory_Mem_host_cmData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rationalNormOne_class_eq_finiteAdelic_det_class : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E))) (z : unitary H.E) (x : Formalism.L2.Herm.unitaryOneFiniteAdeles (host_cmData R H)), Matrix.GeneralLinearGroup.det x.1 = Formalism.L2.Herm.unitaryOneRationalAdele H.F z → e1Q H SQ z = u1Dt H SQ x := by sorry
