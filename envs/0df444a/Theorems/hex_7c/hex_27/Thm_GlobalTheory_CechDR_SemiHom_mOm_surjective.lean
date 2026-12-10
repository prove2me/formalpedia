-- Prove2me | Theorems.hex_7c.hex_27.Thm_GlobalTheory_CechDR_SemiHom_mOm_surjective
-- name    : GlobalTheory.CechDR.SemiHom.mOm_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T08:49:38.929877+00:00
-- url     : https://prove2.me/theorems/7c27e431-127a-581c-8e4c-7b10facd0f38
-- title:
--   Semi Hom: m Om surjective
-- statement:
--   The Semi Hom construction uses the m Om surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamAlgebraQuotientRingSurjectiveAndKernel.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamAlgebraQuotientRingSurjectiveAndKernel.lean#L49-L52

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_09.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamAlgebraQuotientRingSurjectiveAndKernel
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechDR
variable {R B G : Type} [CommRing R] [CommRing B] [Algebra R B] [CommRing G] [Algebra R G]
  {q : B →+* G} (h : SemiHom (RingHom.id R) q)

theorem GlobalTheory.CechDR.SemiHom.mOm_surjective (hq : Function.Surjective q) (j : ℕ) : Function.Surjective (h.mOm j) := by sorry
