-- Prove2me | Theorems.hex_cf.hex_c3.Thm_Formalism_FourierDecayAlt_P_PBC_embV_inj
-- name    : Formalism.FourierDecayAlt.P.PBC.embV_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:40.030837+00:00
-- url     : https://prove2.me/theorems/cfc373f2-84f6-5ea8-84f1-cdf68740cca6
-- title:
--   PBC: emb V inj
-- statement:
--   The PBC construction uses the emb V inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCFinal.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCFinal.lean#L93-L97

import Definitions.hex_ba.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermStep
import Definitions.hex_de.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.PBC.embV_inj (S : C.HidaSetting E Wp Wq) [Nonempty (Fin S.f)] : Function.Injective (embV S) := by sorry
