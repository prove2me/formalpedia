-- Prove2me | Theorems.hex_aa.hex_dd.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_codim_up
-- name    : Formalism.MainNotions.UnusedSlot80.UnivF.codim_up
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:40:19.294054+00:00
-- url     : https://prove2.me/theorems/aadd7a0c-b823-5315-af61-a1d1a10a44e9
-- title:
--   Univ F: codim up
-- statement:
--   The Univ F construction uses the codim up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L538-L555
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L538-L555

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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Submodule
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem Formalism.MainNotions.UnusedSlot80.UnivF.codim_up (τ : K →ₐ[Qp] LL) (τ₀ : K₀ →ₐ[Qp] LL) (hdim : finrank LL ↥(DdRE PD ρ τ) = finrank LL V)
    (hF : ∀ a, FildR PD ρ τ a = (FilCris PD ρ a ⊓ DcrisL PD ρ τ₀).map (ιV PD (LL := LL) (V := V)))
    (η b S : ℕ) (hηb : η < b)
    (hJ : JumpsInV PD ρ τ (Set.Icc (b : ℤ) (b + S) ∪ Set.Icc (-(η : ℤ)) η)) :
    (finrank LL V : ℤ) - finrank LL ↥(FilCris PD ρ b ⊓ DcrisL PD ρ τ₀) =
      ∑ a ∈ Finset.Icc (-(η : ℤ)) η, multV PD ρ τ a := by sorry
