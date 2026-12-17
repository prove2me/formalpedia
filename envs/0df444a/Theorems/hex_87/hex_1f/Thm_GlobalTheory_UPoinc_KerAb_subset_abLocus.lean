-- Prove2me | Theorems.hex_87.hex_1f.Thm_GlobalTheory_UPoinc_KerAb_subset_abLocus
-- name    : GlobalTheory.UPoinc.KerAb.subset_abLocus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:15:23.529707+00:00
-- url     : https://prove2.me/theorems/871fcec1-fd19-5662-b21b-120fc63ac239
-- title:
--   Ker Ab: subset ab Locus
-- statement:
--   The Ker Ab construction uses the subset ab Locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOverOpenPartSubsetAbelianLocus.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOverOpenPartSubsetAbelianLocus.lean#L17-L28

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_58.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsoFreeOrthogonalSupportAndSupISpecializes
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Definitions.hex_c0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOverOpenPartSubsetAbelianLocus
import Theorems.hex_f1.hex_19.Thm_GlobalTheory_SabMapDescent_subset_abLocus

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
open GlobalTheory.UPoinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.KerAb

theorem GlobalTheory.UPoinc.KerAb.subset_abLocus {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] {S : ThetaSys o Ω} {ρ : S.Real}
    {M : RatModel o Ω} {U₀ : M.Z.Opens} {EE : M.Lat S.J} (Zh : ZHOut ρ M U₀ EE) (hO : S.Over₀ M U₀) :
    (U₀ : Set M.Z) ⊆ abLocus Zh.G := by sorry
