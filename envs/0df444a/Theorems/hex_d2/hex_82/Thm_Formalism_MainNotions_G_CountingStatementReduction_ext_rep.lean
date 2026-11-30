-- Prove2me | Theorems.hex_d2.hex_82.Thm_Formalism_MainNotions_G_CountingStatementReduction_ext_rep
-- name    : Formalism.MainNotions.G.CountingStatementReduction.ext_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:32:14.825247+00:00
-- url     : https://prove2.me/theorems/d28246d0-6f13-5abd-a81b-04f7c0f4795f
-- title:
--   Counting Statement Reduction: ext rep
-- statement:
--   The Counting Statement Reduction construction uses the ext rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2140-L2152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2140-L2152

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_4a.hex_6e.Thm_Formalism_CountingSumsFrames_ext_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.ext_rep {K V : Type} [Field K] [AddCommGroup V] [Module K V] {r n : ℕ} {E : GLOps r K V} (hE : IsGLRep E)
    {φ : Fin n → Fin r} (hφ : Function.Injective φ) : IsGLRep (fun a b => E (φ a) (φ b) : GLOps n K V) := by sorry
