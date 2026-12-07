-- Prove2me | Theorems.hex_69.hex_c3.Thm_GlobalTheory_TwistIsom_exists_modN
-- name    : GlobalTheory.TwistIsom.exists_modN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:50:19.433014+00:00
-- url     : https://prove2.me/theorems/69c363ab-451f-5264-902e-e05f812810f1
-- title:
--   Twist Isom: exists mod N
-- statement:
--   The Twist Isom construction uses the exists mod N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleLevelMaps.lean#L73-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleLevelMaps.lean#L73-L206

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleSystemOfLatticeMapsStatement
import Definitions.hex_1a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterionStatement
import Definitions.hex_c6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModNStatement
import Definitions.hex_38.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModNStatement
import Definitions.hex_20.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimultaneousUnitsModNStatement
import Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleLevelMaps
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.TwistIsom.exists_modN (H : Host E) (D : Datum H) (σ : 𝓞 E ≃+* 𝓞 E) (N : ℕ) (hN : 0 < N) :
    ∃ g : D.La →+ D.La,
      (∀ (c : 𝓞 E) (a : D.La), D.ModN N (g (c • a) - σ c • g a)) ∧
      (∀ a : D.La, ∃ b : D.La, D.ModN N (g b - a)) ∧
      (∀ a b : D.La, (N : ℤ) ∣ D.EF (g a) (g b) - D.EF a b) := by sorry
