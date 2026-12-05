-- Prove2me | Theorems.hex_93.hex_c6.Thm_GlobalTheory_GeoTie_NumPt_exists_vV_map
-- name    : GlobalTheory.GeoTie.NumPt.exists_vV_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:22:50.594603+00:00
-- url     : https://prove2.me/theorems/93c6327e-d0bb-5a2e-839f-4896b5ab2d26
-- title:
--   Num Pt: exists v V map
-- statement:
--   The Num Pt construction uses the exists v V map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAlgebraicIntegerPointOfFiniteExtension.lean#L66-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAlgebraicIntegerPointOfFiniteExtension.lean#L66-L103

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_fe.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EvLawsGenFrNonemptyComp
import Definitions.hex_1f.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFld
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_1a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCdvrReadingInCpOfFiniteResidueStatement
import Definitions.hex_75.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgebraicIntegerPointOfFiniteExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoTie GlobalTheory.GeoTie.NumPt
variable {V : Type} {K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K]
  [Algebra V K] [IsFractionRing V K]
  {V' : Type} {K' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V'] [Field K']
  [Algebra V' K'] [IsFractionRing V' K']

theorem GlobalTheory.GeoTie.NumPt.exists_vV_map (ψ : K →+* K') (hψ : ∀ a : V, ψ (algebraMap V K a) ∈ Set.range (algebraMap V' K')) :
    ∃ r : ℕ, ∀ x, vV V' (ψ x) = (r : ℤ) * vV V x := by sorry
