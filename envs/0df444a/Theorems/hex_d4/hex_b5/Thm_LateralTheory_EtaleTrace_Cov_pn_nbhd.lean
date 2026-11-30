-- Prove2me | Theorems.hex_d4.hex_b5.Thm_LateralTheory_EtaleTrace_Cov_pn_nbhd
-- name    : LateralTheory.EtaleTrace.Cov.pn_nbhd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:42:44.168248+00:00
-- url     : https://prove2.me/theorems/d4b513b2-32db-4900-ace6-5dd2e9329010
-- title:
--   Cov: pn nbhd
-- statement:
--   The Cov construction uses the pn nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOnAgreePf.lean#L28-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOnAgreePf.lean#L28-L43

import Definitions.hex_9f.hex_bd.Def_Development_EtaleCohomology_EtaleTrace_GenOutGluePf
import Definitions.hex_93.hex_0c.Def_Development_EtaleCohomology_EtaleTrace_GenOnAgreePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
variable {k : Type} [Field k] {N : ℕ}

theorem LateralTheory.EtaleTrace.Cov.pn_nbhd (y : PN k N) (W : (PN k N).Opens) (hy : y ∈ W) :
    ∃ n, 0 < n ∧ ∃ F ∈ homogeneousSubmodule (Fin (N + 1)) k n,
      y ∈ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) k) F ∧
      Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) k) F ≤ W := by sorry
