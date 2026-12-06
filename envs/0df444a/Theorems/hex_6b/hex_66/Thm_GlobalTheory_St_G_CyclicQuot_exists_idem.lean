-- Prove2me | Theorems.hex_6b.hex_66.Thm_GlobalTheory_St_G_CyclicQuot_exists_idem
-- name    : GlobalTheory.St.G.CyclicQuot.exists_idem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:17:03.968474+00:00
-- url     : https://prove2.me/theorems/6b66a567-d755-5044-bdc0-69878314c42f
-- title:
--   Cyclic Quot: exists idem
-- statement:
--   The Cyclic Quot construction uses the exists idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalHermitianDualQuotientCyclicSplitPlace.lean#L92-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalHermitianDualQuotientCyclicSplitPlace.lean#L92-L121

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_f9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponentsStatement
import Definitions.hex_40.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHermitianDualQuotientCyclicSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.CyclicQuot
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.St.G.CyclicQuot.exists_idem [StarRing E] (cm : CMData F E) (v : HeightOneSpectrum (𝓞 F))
    (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
    (h1 : ∀ x, sp (sigR cm.sig (v.adicCompletion F) x) = swapR _ (sp x))
    (h2 : ∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a)) :
    ∃ e ∈ intV E v, sp e = (1, 0) := by sorry
