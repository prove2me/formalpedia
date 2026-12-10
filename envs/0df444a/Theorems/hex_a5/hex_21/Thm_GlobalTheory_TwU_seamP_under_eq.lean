-- Prove2me | Theorems.hex_a5.hex_21.Thm_GlobalTheory_TwU_seamP_under_eq
-- name    : GlobalTheory.TwU.seamP_under_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T14:47:30.575145+00:00
-- url     : https://prove2.me/theorems/a521502e-a4eb-5cb2-b63e-16c059f9bfb1
-- title:
--   Tw U: seam P under eq
-- statement:
--   The Tw U construction uses the seam P under eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnPrimeToBasePrimePreservesCommonPlace.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnPrimeToBasePrimePreservesCommonPlace.lean#L8-L37

import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_79.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnPrimeToBasePrimePreservesCommonPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TwU
open GlobalTheory GlobalTheory.TwU

theorem GlobalTheory.TwU.seamP_under_eq : ∀ (D : D7) (X : Fields) (s : Seam D X), s.Ok → X.Ok → ∀ P Q : HeightOneSpectrum (𝓞 X.E), P.under (𝓞 X.F) = Q.under (𝓞 X.F) → (seamP s P).under (𝓞 D.host.F) = (seamP s Q).under (𝓞 D.host.F) := by sorry
