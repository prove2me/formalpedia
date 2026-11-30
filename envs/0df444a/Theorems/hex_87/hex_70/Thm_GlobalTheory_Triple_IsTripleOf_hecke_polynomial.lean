-- Prove2me | Theorems.hex_87.hex_70.Thm_GlobalTheory_Triple_IsTripleOf_hecke_polynomial
-- name    : GlobalTheory.Triple.IsTripleOf.hecke_polynomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:09:31.860079+00:00
-- url     : https://prove2.me/theorems/8770f54c-16f9-561b-b82d-71d9401e3e8f
-- title:
--   Is Triple Of: hecke polynomial
-- statement:
--   The Is Triple Of construction uses the hecke polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOneOfIsOfFinOrderOfCharpoly.lean#L211-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOneOfIsOfFinOrderOfCharpoly.lean#L211-L221

import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_42.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffProdOneSubCMulX
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ForallFieldIffForallSubgroup
import Definitions.hex_1d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfIsOfFinOrderOfCharpoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Triple
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction.Gen
open Formalism.L2.Host (HChar CharFrame)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE)
open GlobalTheory.TripleGal (UnrRho HkFrob)
variable {D : D7} {X : NTw D.R D.host D.what₂ D.LL0 D.nd} {i : X.Tw}
variable {C : CharFrame D} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} {s : X.Sig i}
variable {Y : NExp D.R D.host D.what₂ D.LL0 D.nd X}

theorem GlobalTheory.Triple.IsTripleOf.hecke_polynomial (h : IsTripleOf Y) (hi : X.NonzeroIndexPlace i) (s : X.Sig i) {P : PlE D.host} (hS : P ∉ X.S0 i)
    (hP : IsSplitPl D.host P) {g : GalE D} (hF : IsFrob (F := D.host.E) (D.nd.plOm.1 P) (normV P) g⁻¹) :
    ∑ k ∈ Finset.range (D.R.r + 1), monomial k ((-1 : X.O i) ^ k * ((normV P : ℕ) : X.O i) ^ (k * (k - 1) / 2) *
      X.hEig i s k P) = (matW s g).charpolyRev.map (algebraMap (X.O0 i) (X.O i)) := by sorry
