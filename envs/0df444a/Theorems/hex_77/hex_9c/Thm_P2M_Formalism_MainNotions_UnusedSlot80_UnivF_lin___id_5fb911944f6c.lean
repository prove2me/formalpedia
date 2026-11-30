-- Prove2me | Theorems.hex_77.hex_9c.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivF_lin___id_5fb911944f6c
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UnivF_lin___id_5fb911944f6c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:32:49.911444+00:00
-- url     : https://prove2.me/theorems/779ca880-eef4-5d6e-9bc1-0e804bc86eac
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Univ F lin   id 5fb911944f6c: P2 M Formalism Main Notions Unused Slot80 Univ F lin   id 5fb911944f6c
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Univ F lin   id 5fb911944f6c construction uses the P2 M Formalism Main Notions Unused Slot80 Univ F lin   id 5fb911944f6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L1011-L1014
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L1011-L1014

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL)
omit [TopologicalSpace G]

theorem P2M_Formalism_MainNotions_UnusedSlot80_UnivF_lin___id_5fb911944f6c {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (u w' : R) (κ κ' : ℕ)
    (P S2 S3 : M) :
    u ^ κ' • (u ^ κ • (w' • P) - (w' • S2 - S3)) = w' • (u ^ κ' • (u ^ κ • P - S2)) + u ^ κ' • S3 := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UnivF».«lin_γ_id» := P2M_Formalism_MainNotions_UnusedSlot80_UnivF_lin___id_5fb911944f6c
