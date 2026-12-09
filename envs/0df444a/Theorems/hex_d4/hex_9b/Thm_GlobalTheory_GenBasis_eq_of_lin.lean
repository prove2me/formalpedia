-- Prove2me | Theorems.hex_d4.hex_9b.Thm_GlobalTheory_GenBasis_eq_of_lin
-- name    : GlobalTheory.GenBasis.eq_of_lin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:42:09.920034+00:00
-- url     : https://prove2.me/theorems/d49b3847-2d4e-5471-aa9b-c5cd69c97fe4
-- title:
--   Gen Basis: eq of lin
-- statement:
--   The Gen Basis construction uses the eq of lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpansionIndependentSections.lean#L168-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpansionIndependentSections.lean#L168-L183

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_43.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ScalCompSpecMap
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Definitions.hex_5e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionIndependentSections
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.FieldBaseChange
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GenBasis
variable {R : Type} [CommRing R] [IsDomain R] (G : Over (Sp R))
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} [GrpObj G]
  [IsCommMonObj G] (U : Unif I D A G) {N n : ℕ} (σ : Fin n → H0 U.LG.L N)

theorem GlobalTheory.GenBasis.eq_of_lin (s : LB.Sec (LPow G U.LG.L (N : ℤ) (baseK R))) (c : Fin n → Γ(Sp (FractionRing R), ⊤))
    (h : Lin G U.LG.L N (toBase (algebraMap R (FractionRing R))) (fun i => upSec G (σ i)) c s) :
    toK G U s = ∑ i, (Scheme.ΓSpecIso (CommRingCat.of (FractionRing R))).hom.hom (c i) •
      resK U.toUnifPre N (σ i) := by sorry
