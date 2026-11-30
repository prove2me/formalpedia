-- Prove2me | Theorems.hex_8d.hex_67.Thm_LateralTheory_EtaleTrace_LProperPf_bij
-- name    : LateralTheory.EtaleTrace.LProperPf.bij
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:45.727129+00:00
-- url     : https://prove2.me/theorems/8d678208-4663-5bed-b8f2-8dad1920cf75
-- title:
--   LProper Pf: bij
-- statement:
--   The LProper Pf construction uses the bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LProperPf.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LProperPf.lean#L11-L24

import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_8f.hex_c7.Def_Development_EtaleCohomology_EtaleTrace_LProperPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LProperPf
open LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.LProperPf.bij (k : Type) [Field k] (N : ℕ) :
    Function.Bijective (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)) := by sorry
