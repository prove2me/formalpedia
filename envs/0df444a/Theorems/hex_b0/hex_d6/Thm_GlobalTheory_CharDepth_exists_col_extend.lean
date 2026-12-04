-- Prove2me | Theorems.hex_b0.hex_d6.Thm_GlobalTheory_CharDepth_exists_col_extend
-- name    : GlobalTheory.CharDepth.exists_col_extend
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:22:42.156938+00:00
-- url     : https://prove2.me/theorems/b0d6f20f-cf5b-5525-b5a8-6082950f0688
-- title:
--   Char Depth: exists col extend
-- statement:
--   The Char Depth construction uses the exists col extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ChartDepthLeOfCharacterFlags.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ChartDepthLeOfCharacterFlags.lean#L26-L33

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_d4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharacterGermValuationEqColumnTypedStatement
import Definitions.hex_18.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartLocalDepthLeOfValuedExtensionBoundStatement
import Definitions.hex_dd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeDirectionsEigenbasisValuedIntegersStatement
import Definitions.hex_2e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalBiextensionIntegralChartValuedExtensStatement
import Definitions.hex_e2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValuationBlockPolynomialGeProdStatement
import Definitions.hex_ed.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartDepthLeOfCharacterFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CharDepth

theorem GlobalTheory.CharDepth.exists_col_extend {ι κ α : Type} (β : ι → κ) (hβ : Function.Injective β) (g : ι → α) (x : α) :
    ∃ G : κ → α, (∀ i, G (β i) = g i) ∧ ∀ b, G b = x ∨ ∃ i, G b = g i := by sorry
