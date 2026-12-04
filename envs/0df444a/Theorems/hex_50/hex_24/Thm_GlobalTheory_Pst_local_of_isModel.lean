-- Prove2me | Theorems.hex_50.hex_24.Thm_GlobalTheory_Pst_local_of_isModel
-- name    : GlobalTheory.Pst.local_of_isModel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:33:29.330203+00:00
-- url     : https://prove2.me/theorems/5024a5a0-309c-5668-b695-bd8f0faf2130
-- title:
--   Pst: local of is Model
-- statement:
--   The Pst construction uses the local of is Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalFilDR.lean#L294-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalFilDR.lean#L294-L309

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable [NumberField E]
variable {pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω}
  {br : ∀ w : HeightOneSpectrum (𝓞 E), w ∈ placesOver E l → LocBridge l E Ω (Dec (F := E) (pl w)) O}
  (hpl : ∀ w, IsPlaceOver (pl w) w) (hbr : ∀ w hw, Induces (br w hw))
include hpl hbr

theorem GlobalTheory.Pst.local_of_isModel {m : ℕ} {r : G E Ω →* GL (Fin m) (Om l)} {w : HeightOneSpectrum (𝓞 E)}
    {hw : w ∈ placesOver E l} {L : FinExt l} {r' : ↥(Dec (F := E) (pl w)) →* GL (Fin m) ↥L.1}
    (h : IsModel (br w hw) (resDec pl r w) L r') :
    (IsCrysW P pl br r w ↔ (br w hw).IsCrysE P L r') ∧
    (IsdRW P pl br r w ↔ (br w hw).IsdRE P L r') ∧
    (IsPotCrysW P pl br r w ↔ (br w hw).IsPotCrysE P L r') ∧
    ∀ (τ : E →+* Om l) (τ' : ↥(br w hw).Kw.1 →ₐ[ℚ_[l]] ↥L.1), IsInduced (br w hw) τ τ' →
      ((br w hw).IsdRE P L r' → ∀ a : ℤ, a ∈ jumpsW P pl br r τ ↔ (br w hw).IsJumpE P L r' τ' a) ∧
      ((br w hw).IsdRE P L r' → ∀ a : ℤ,
        ((jumpsW P pl br r τ).count a : ℤ) = (br w hw).multE P L r' τ' a) := by sorry
