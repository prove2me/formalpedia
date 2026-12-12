-- Prove2me | Theorems.hex_56.hex_d8.Thm_GlobalTheory_GtHodge_mem_of_derivation
-- name    : GlobalTheory.GtHodge.mem_of_derivation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:43:37.822398+00:00
-- url     : https://prove2.me/theorems/56d8db35-91f0-50ce-85ba-1a7da2daa454
-- title:
--   Gt Hodge: mem of derivation
-- statement:
--   The Gt Hodge construction uses the mem of derivation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianHodgeBundleIso.lean#L47-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianHodgeBundleIso.lean#L47-L72

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_6b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianHodgeBundleIso
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.Conormal GlobalTheory.LieVB GlobalTheory.SiegelTor
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.GtHodge
variable {R A C X : Type} [CommRing R] [CommRing A] [CommRing C] [AddCommGroup X]
  (φ : A →+* C) (v : Multiplicative X →* C)

theorem GlobalTheory.GtHodge.mem_of_derivation {N κ : Type} [AddCommGroup N] [Module R N] [Fintype κ]
    (b : Module.Basis κ ℤ X) (hb : Function.Surjective
      (AddMonoidAlgebra.liftNCRingHom φ v fun _ _ => Commute.all _ _))
    (ε : C →+* R) (D : C →+ N) (hD : ∀ a c, D (a * c) = ε a • D c + ε c • D a)
    (p : Submodule R N) (hA : ∀ a, D (φ a) ∈ p) (hv : ∀ k, D (v (.ofAdd (b k))) ∈ p) (c : C) :
    D c ∈ p := by sorry
