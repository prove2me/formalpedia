-- Prove2me | Theorems.hex_66.hex_be.Thm_GlobalTheory_EtC_KumUnit_pi_unitSec
-- name    : GlobalTheory.EtC.KumUnit.pi_unitSec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T01:32:16.693148+00:00
-- url     : https://prove2.me/theorems/66be74d0-ee8b-5bb6-8538-925c80db6fd8
-- title:
--   Kum Unit: pi unit Sec
-- statement:
--   The Kum Unit construction uses the pi unit Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerConnectingUnitClassEqKummerClass.lean#L140-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerConnectingUnitClassEqKummerClass.lean#L140-L148

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_86.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSecOfSubsingleton
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_42.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsGlueOfLocallyUniqueStatement
import Definitions.hex_9c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLocalRootOfUnitOfKummerStatement
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSplittingDifferenceMulRootOfUnityStatement
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerConnectingUnitClassEqKummerClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumUnit
open GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.KumUnit.pi_unitSec {q : ℕ} (κ : Tz q ⟶ Gm) (h0 : κ ≫ ((q : ℤ) • 𝟙 Gm) = 0)
    (h5 : ∀ (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) → Function.Bijective (Sec.map (cokernel.desc κ ((q : ℤ) • 𝟙 Gm) h0) (U := U)))
    {X : Scheme.{0}} (u : (Γ(X, ⊤))ˣ) (c : Sec (cokernel κ) X) (hq : IsUnit (q : Γ(X, ⊤)))
    (hc : Sec.map (cokernel.desc κ ((q : ℤ) • 𝟙 Gm) h0) c = unitSec u) {V : Scheme.{0}} (y : V ⟶ X) (v : (Γ(V, ⊤))ˣ)
    (hv : v ^ q = Units.map y.appTop.hom.toMonoidHom u) : Sec.map (cokernel.π κ) (unitSec v) = Sec.res y c := by sorry
