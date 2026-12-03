-- Prove2me | Theorems.hex_c9.hex_b8.Thm_P2M_LateralTheory_EtaleTrace_Cov_eval__mem_subring_bdcf974b1258
-- name    : P2M_LateralTheory_EtaleTrace_Cov_eval__mem_subring_bdcf974b1258
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:27.724048+00:00
-- url     : https://prove2.me/theorems/c9b8a5a7-1348-50a4-be43-fd8e8a9de261
-- title:
--   P2 M Lateral Theory Etale Trace Cov eval  mem subring bdcf974b1258: P2 M Lateral Theory Etale Trace Cov eval  mem subring bdcf974b1258
-- statement:
--   The P2 M Lateral Theory Etale Trace Cov eval  mem subring bdcf974b1258 construction uses the P2 M Lateral Theory Etale Trace Cov eval  mem subring bdcf974b1258 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean#L19-L24

import Definitions.hex_93.hex_72.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfDense
import Definitions.hex_04.hex_62.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfAll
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

theorem P2M_LateralTheory_EtaleTrace_Cov_eval__mem_subring_bdcf974b1258 {k K : Type} [Field k] [Field K] {n : ℕ} (f : k →+* K) (S : Subring K)
    (hf : ∀ c, f c ∈ S) (u : Fin n → K) (hu : ∀ j, u j ∈ S) (g : MvPolynomial (Fin n) k) : eval₂ f u g ∈ S := by sorry

alias «LateralTheory».«EtaleTrace».«Cov».«eval₂_mem_subring» := P2M_LateralTheory_EtaleTrace_Cov_eval__mem_subring_bdcf974b1258
