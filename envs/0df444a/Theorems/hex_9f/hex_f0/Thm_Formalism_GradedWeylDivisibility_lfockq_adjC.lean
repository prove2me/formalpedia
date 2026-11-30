-- Prove2me | Theorems.hex_9f.hex_f0.Thm_Formalism_GradedWeylDivisibility_lfockq_adjC
-- name    : Formalism.GradedWeylDivisibility.lfockq_adjC
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:53:28.596347+00:00
-- url     : https://prove2.me/theorems/9ff0c73a-f04e-4302-afe8-08c712e81bc2
-- title:
--   Graded Weyl Divisibility: lfockq adj C
-- statement:
--   The Graded Weyl Divisibility construction uses the lfockq adj C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/FockQRowDivAdj.lean#L105-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/FockQRowDivAdj.lean#L105-L139

import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_04.hex_c4.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFockqLemmas
import Definitions.hex_0b.hex_30.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ProdFactorialSupportSubSingle
import Definitions.hex_59.hex_4e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFocksLemmas
import Definitions.hex_06.hex_94.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockRowAdj
import Definitions.hex_0d.hex_a8.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowDivAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.REAL
noncomputable section
open Formalism Formalism.GradedWeylDivisibility

theorem Formalism.GradedWeylDivisibility.lfockq_adjC {r n : ℕ} (a b : Fin r) (k : ℕ) (F G : MvPolynomial (Fin r × Fin n) ℂ) :
    fockF (rowDiv ℂ a b k F) G = fockF F (rowDiv ℂ b a k G) := by sorry
