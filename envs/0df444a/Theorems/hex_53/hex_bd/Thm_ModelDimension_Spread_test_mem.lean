-- Prove2me | Theorems.hex_53.hex_bd.Thm_ModelDimension_Spread_test_mem
-- name    : ModelDimension.Spread.test_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:49:52.14507+00:00
-- url     : https://prove2.me/theorems/53bd8e8d-745a-5d62-99bd-00027a5b8599
-- title:
--   Spread: test mem
-- statement:
--   The Spread construction uses the test mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/TestMem.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/TestMem.lean#L49-L58

import Mathlib
import Definitions.hex_62.hex_e8.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecDesc
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_22.hex_c3.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_TestMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open ModelDimension ModelDimension.Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem ModelDimension.Spread.test_mem {K Ω : Type} [Field K] [CommRing Ω] [Algebra K Ω] (q : TRing K) (φ : q.R →ₐ[K] Ω) (A : Subring Ω)
    (hc : ∀ a : K, algebraMap K Ω a ∈ A) (hx : ∀ i, φ (Ideal.Quotient.mk q.I (MvPolynomial.X i)) ∈ A) (r : q.R) :
    φ r ∈ A := by sorry
