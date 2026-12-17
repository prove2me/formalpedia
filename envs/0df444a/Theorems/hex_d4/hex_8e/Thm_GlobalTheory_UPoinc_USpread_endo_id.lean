-- Prove2me | Theorems.hex_d4.hex_8e.Thm_GlobalTheory_UPoinc_USpread_endo_id
-- name    : GlobalTheory.UPoinc.USpread.endo_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:16:59.144494+00:00
-- url     : https://prove2.me/theorems/d48e8241-a021-5d8d-9676-a516b6a4f3fe
-- title:
--   USpread: endo id
-- statement:
--   The USpread construction uses the endo id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRechartingClassicalTraitSameGeometricFibr.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRechartingClassicalTraitSameGeometricFibr.lean#L27-L39

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_ef.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameAt
import Definitions.hex_4c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisationsCommonGenericFibreOfCommonThirdStatement
import Definitions.hex_92.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonBaseChangePolarizedAbelianSchemeOfGeStatement
import Definitions.hex_f2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoPull
import Definitions.hex_c2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRechartingClassicalTraitSameGeometricFibr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.UPoinc.USpread.endo_id {R O : Type} [CommRing R] [CommRing O] [IsDomain O] (f : R →+* O)
    (hf : ∀ o : O, ∃ a b : R, f b ≠ 0 ∧ f b * o = f a) (σ : Sp O ⟶ Sp O) (h : σ ≫ spMap f = spMap f) : σ = 𝟙 _ := by sorry
