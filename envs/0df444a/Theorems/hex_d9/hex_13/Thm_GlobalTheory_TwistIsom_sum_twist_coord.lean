-- Prove2me | Theorems.hex_d9.hex_13.Thm_GlobalTheory_TwistIsom_sum_twist_coord
-- name    : GlobalTheory.TwistIsom.sum_twist_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:50:12.300477+00:00
-- url     : https://prove2.me/theorems/d913d132-df2e-5d34-888b-9e6aeabe318c
-- title:
--   Twist Isom: sum twist coord
-- statement:
--   The Twist Isom construction uses the sum twist coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleLevelMaps.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleLevelMaps.lean#L15-L22

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleSystemOfLatticeMapsStatement
import Definitions.hex_1a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterionStatement
import Definitions.hex_c6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModNStatement
import Definitions.hex_38.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModNStatement
import Definitions.hex_20.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimultaneousUnitsModNStatement
import Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleLevelMaps
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.TwistIsom

theorem GlobalTheory.TwistIsom.sum_twist_coord {ι κ R M : Type} [Fintype ι] [Fintype κ] [CommRing R] [AddCommGroup M] [Module R M]
    (σ : R ≃+* R) (x : R) (α : κ → ℤ) (ck : κ → ι → R) (e : ι → M) :
    ∑ k, α k • ∑ i, (x * σ (ck k i)) • e i = ∑ i, (x * σ (∑ k, (α k : R) * ck k i)) • e i := by sorry
