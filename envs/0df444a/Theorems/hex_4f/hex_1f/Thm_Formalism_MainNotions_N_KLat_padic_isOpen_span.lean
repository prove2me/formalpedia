-- Prove2me | Theorems.hex_4f.hex_1f.Thm_Formalism_MainNotions_N_KLat_padic_isOpen_span
-- name    : Formalism.MainNotions.N.KLat.padic_isOpen_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:36:05.655147+00:00
-- url     : https://prove2.me/theorems/4f1f5641-e9fb-551b-a1a3-97e1eac49f2b
-- title:
--   KLat: padic is Open span
-- statement:
--   The KLat construction uses the padic is Open span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean#L13-L23

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)

theorem Formalism.MainNotions.N.KLat.padic_isOpen_span {ℓ : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
    (hO : PadicCoeff ℓ O) {a : O} (ha : a ≠ 0) : IsOpen ((Ideal.span {a} : Ideal O) : Set O) := by sorry
