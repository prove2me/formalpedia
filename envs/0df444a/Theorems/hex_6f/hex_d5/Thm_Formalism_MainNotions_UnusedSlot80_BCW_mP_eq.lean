-- Prove2me | Theorems.hex_6f.hex_d5.Thm_Formalism_MainNotions_UnusedSlot80_BCW_mP_eq
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.mP_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:52:19.544412+00:00
-- url     : https://prove2.me/theorems/6fd5c7f6-5c95-5dc2-9cd5-db87a881cb38
-- title:
--   BCW: m P eq
-- statement:
--   The BCW construction uses the m P eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L250-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L250-L255

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL LL' : Type} [Field LL] [Field LL']
    [Algebra Qp LL] [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL']
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem Formalism.MainNotions.UnusedSlot80.BCW.mP_eq (φ : LL' →ₗ[LL] LL) (ρ : Representation LL G V) (g : G) (u : LL' ⊗[LL] V)
    (x : (LL' ⊗[LL] V) ⊗[Qp] B) (h : u ⊗ₜ[Qp] (1 : B) = actVB PD (bρ LL' ρ) g x - x) :
    prj φ V u ⊗ₜ[Qp] (1 : B) = actVB PD ρ g (mP φ x) - mP φ x := by sorry
