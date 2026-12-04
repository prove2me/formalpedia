-- Prove2me | Theorems.hex_65.hex_23.Thm_GlobalTheory_DefU_Inert_eq_of_under_eq
-- name    : GlobalTheory.DefU.Inert.eq_of_under_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:36:35.804428+00:00
-- url     : https://prove2.me/theorems/6523b49f-f118-520f-a87b-0dd8bda1cf3e
-- title:
--   Inert: eq of under eq
-- statement:
--   The Inert construction uses the eq of under eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedPlaceUnitaryLocalPointsEquivLocalUnitaryGro.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedPlaceUnitaryLocalPointsEquivLocalUnitaryGro.lean#L23-L28

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_c8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedPlaceUnitaryLocalPointsEquivLocalUnitaryGro
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.Inert
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.DefU.Inert.eq_of_under_eq {w u : HeightOneSpectrum (𝓞 E)} (hw : ConjPl (IsCMField.complexConj E).toRingEquiv w w)
    (hu : u.under (𝓞 (maximalRealSubfield E)) = w.under (𝓞 (maximalRealSubfield E))) : u = w := by sorry
