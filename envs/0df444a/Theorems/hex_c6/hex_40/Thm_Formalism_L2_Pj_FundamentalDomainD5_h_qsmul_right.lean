-- Prove2me | Theorems.hex_c6.hex_40.Thm_Formalism_L2_Pj_FundamentalDomainD5_h_qsmul_right
-- name    : Formalism.L2.Pj.FundamentalDomainD5.h_qsmul_right
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:03:52.614492+00:00
-- url     : https://prove2.me/theorems/c640febd-d086-4566-a63a-b7026b9b7e27
-- title:
--   Fundamental Domain D5: h qsmul right
-- statement:
--   The Fundamental Domain D5 construction uses the h qsmul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/HQsmulRight.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/HQsmulRight.lean#L87-L89

import Definitions.hex_b4.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_RhoDotSelf
import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_9a.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_HQsmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.FundamentalDomainD5
open NumberField Matrix ComplexConjugate ReciprocityTheory.MultiplicativeHeights
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {r : ℕ}
variable (S : HermForm K r)

theorem Formalism.L2.Pj.FundamentalDomainD5.h_qsmul_right (q : ℚ) (x y : Fin r → K) : S.h x (q • y) = (q : K) * S.h x y := by sorry
