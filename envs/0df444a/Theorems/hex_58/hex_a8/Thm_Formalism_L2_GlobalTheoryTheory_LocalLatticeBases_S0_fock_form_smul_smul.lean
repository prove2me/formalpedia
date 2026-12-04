-- Prove2me | Theorems.hex_58.hex_a8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_fock_form_smul_smul
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.fock_form_smul_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:00:48.410402+00:00
-- url     : https://prove2.me/theorems/58a8e664-7c12-55ab-839e-b126b4bff1bd
-- title:
--   S0: fock form smul smul
-- statement:
--   The S0 construction uses the fock form smul smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PolynomialFunctionFrameTranslate.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PolynomialFunctionFrameTranslate.lean#L17-L25

import Definitions.hex_fb.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_MetricDisjointSupportOrthogonal
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_ee.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PolynomialFunctionFrameTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Forms NumberField Classical Formalism.UG IsDedekindDomain
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.fock_form_smul_smul (c : ℂ) (f : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    Formalism.REAL.fockF (c • f) (c • f) = (c * starRingEnd ℂ c) * Formalism.REAL.fockF f f := by sorry
