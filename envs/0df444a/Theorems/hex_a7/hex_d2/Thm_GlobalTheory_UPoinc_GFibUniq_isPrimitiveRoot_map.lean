-- Prove2me | Theorems.hex_a7.hex_d2.Thm_GlobalTheory_UPoinc_GFibUniq_isPrimitiveRoot_map
-- name    : GlobalTheory.UPoinc.GFibUniq.isPrimitiveRoot_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:08:24.91659+00:00
-- url     : https://prove2.me/theorems/a7d271bf-ebc9-598e-8a9f-bd3f50fc413f
-- title:
--   GFib Uniq: is Primitive Root map
-- statement:
--   The GFib Uniq construction uses the is Primitive Root map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLatticeAtFibreUniqueUpToIso.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLatticeAtFibreUniqueUpToIso.lean#L17-L22

import Mathlib
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsExt
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtIffOfSpecializes
import Definitions.hex_9f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeAtFibreUniqueUpToIso
import Theorems.hex_b0.hex_4e.Thm_GlobalTheory_FullSiegel_isPrimitiveRoot_map
import Theorems.hex_dd.hex_37.Thm_GlobalTheory_TestValuation_isPrimitiveRoot_map
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_TorsRootParam_isPrimitiveRoot_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.FibLat
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.GFibUniq

theorem GlobalTheory.UPoinc.GFibUniq.isPrimitiveRoot_map {o : Type} [CommRing o] [IsDomain o] {ζ : o} {L : ℕ} (hL : 0 < L)
    (hζ : IsPrimitiveRoot ζ L) (hu : IsUnit (L : o)) (κ : Type) [Field κ] (a : o →+* κ) : IsPrimitiveRoot (a ζ) L := by sorry
