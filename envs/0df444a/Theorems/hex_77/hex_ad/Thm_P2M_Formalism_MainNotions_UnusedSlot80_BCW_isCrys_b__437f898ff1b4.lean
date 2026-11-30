-- Prove2me | Theorems.hex_77.hex_ad.Thm_P2M_Formalism_MainNotions_UnusedSlot80_BCW_isCrys_b__437f898ff1b4
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_BCW_isCrys_b__437f898ff1b4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:10:35.03763+00:00
-- url     : https://prove2.me/theorems/77ad31a6-d855-4741-a035-f365beb94c7d
-- title:
--   P2 M Formalism Main Notions Unused Slot80 BCW is Crys b  437f898ff1b4: P2 M Formalism Main Notions Unused Slot80 BCW is Crys b  437f898ff1b4
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 BCW is Crys b  437f898ff1b4 construction uses the P2 M Formalism Main Notions Unused Slot80 BCW is Crys b  437f898ff1b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MatOfEquiv.lean#L37-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MatOfEquiv.lean#L37-L55

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_98.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_Imports
import Definitions.hex_46.hex_b0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CoefExt
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_e6.hex_b8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MatOfEquiv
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
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL LL' : Type} [Field LL] [Field LL'] [Algebra Qp LL]
    [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL']
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem P2M_Formalism_MainNotions_UnusedSlot80_BCW_isCrys_b__437f898ff1b4 {k : ℕ} (b : Module.Basis (Fin k) LL V) (ρ : Representation LL G V)
    (h : IsCrys PD ρ) : IsCrys PD (bρ LL' ρ) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«BCW».«isCrys_bρ» := P2M_Formalism_MainNotions_UnusedSlot80_BCW_isCrys_b__437f898ff1b4
