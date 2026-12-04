-- Prove2me | Theorems.hex_a8.hex_a6.Thm_GlobalTheory_InertLoc_exists_chart_cm
-- name    : GlobalTheory.InertLoc.exists_chart_cm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:54:31.894044+00:00
-- url     : https://prove2.me/theorems/a8a65687-1eeb-5131-ae7c-a819e6eab3c5
-- title:
--   Inert Loc: exists chart cm
-- statement:
--   The Inert Loc construction uses the exists chart cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDeltaPsi.lean#L88-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDeltaPsi.lean#L88-L198

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiser
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeltaPsi
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum Formalism.IndefR.Mult
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.InertLoc
open Formalism.UG (intL IsUnramInv UJ GLint cT bc)
open GlobalTheory.PlaceComp GlobalTheory.SelfDualGenus GlobalTheory.InertDoubleCoset
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing

theorem GlobalTheory.InertLoc.exists_chart_cm (hc : CMData (maximalRealSubfield E) E)
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))} {P : HeightOneSpectrum (𝓞 E)}
    {e : AF (maximalRealSubfield E) ⊗[maximalRealSubfield E] E} (he : IsIdemOf E v e)
    (hin : Formalism.UG.IsInertAt (maximalRealSubfield E) E v P) :
    ∃ (ϖ : P.adicCompletion E) (σ : P.adicCompletion E →+* P.adicCompletion E) (q : ℕ)
      (π : AF (maximalRealSubfield E) ⊗[maximalRealSubfield E] E →+* P.adicCompletion E), IsUnramInv ϖ σ q ∧
      (Function.Surjective π ∧ (∀ a, π a = 0 ↔ e * a = 0) ∧
        (∀ x : E, π (inclR (AF (maximalRealSubfield E)) x) = algebraMap E _ x) ∧
        (∀ z, π (sigR (AF (maximalRealSubfield E)) hc.sig z) = σ (π z)) ∧
        ∀ a, finP _ E (e * a) ∈ intA (maximalRealSubfield E) E ↔ π a ∈ intL _) ∧
      ∀ V : HSpace E, ∃ (β : GL (Fin V.rank) (P.adicCompletion E))
        (ι : UJ σ (1 : Matrix (Fin V.rank) (Fin V.rank) (P.adicCompletion E)) →* HA (AF (maximalRealSubfield E)) hc.sig V.gram),
        (cT σ β.1 * V.gram.map (algebraMap E _) * β.1 = 1 ∧
          ∀ y : Fin V.rank → AF (maximalRealSubfield E) ⊗[maximalRealSubfield E] E,
            (fun i => finP _ E (e * y i)) ∈ lamHat (maximalRealSubfield E) V ↔
              ∀ i, ((β⁻¹).1 *ᵥ fun k => π (y k)) i ∈ intL _) ∧
        (∀ g, Supp hc V e (ι g)) ∧
        (∀ g, (HA.mat (AF (maximalRealSubfield E)) hc.sig V.gram (ι g)).1.map π = β.1 * g.1.1 * (β⁻¹).1) ∧
        (∀ x, Supp hc V e x → ∃ g, ι g = x) ∧
        ∀ g, (IsFin hc V (ι g) ∧ Stab hc V (ι g)) ↔ g.1 ∈ GLint (Fin V.rank) (intL _) := by sorry
