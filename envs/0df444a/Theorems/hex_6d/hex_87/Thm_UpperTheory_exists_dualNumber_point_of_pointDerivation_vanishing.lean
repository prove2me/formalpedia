-- Prove2me | Theorems.hex_6d.hex_87.Thm_UpperTheory_exists_dualNumber_point_of_pointDerivation_vanishing
-- name    : UpperTheory.exists_dualNumber_point_of_pointDerivation_vanishing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:56:25.825441+00:00
-- url     : https://prove2.me/theorems/6d872bbd-ba47-5627-b031-8ca0a5f403df
-- title:
--   Upper Theory: exists dual Number point of point Derivation vanishing
-- statement:
--   The Upper Theory construction uses the exists dual Number point of point Derivation vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsDualNumberPointOfPointDerivationVanishing.lean#L212-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsDualNumberPointOfPointDerivationVanishing.lean#L212-L225

import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
import Definitions.hex_aa.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_WeightedPresExistsAlgHomExtensionOfAdicComplete
import Definitions.hex_75.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_DerHom
import Definitions.hex_b6.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GrGen
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_bb.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsDualNumberPointOfPointDerivationVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.U3.Mop

theorem UpperTheory.exists_dualNumber_point_of_pointDerivation_vanishing :
    ∀ {l : ℕ} [Fact l.Prime] {c : Coef l} {R S : Type} [CommRing R] [Algebra c.O R] [IsCO c.O R] [CommRing S] [Algebra c.O S] [IsCO c.O S]
          (W : WPres c.O ℤ R) (h : W.HasOrigin) (qh : R →ₐ[c.O] S), Function.Surjective qh → ∀ {κ : Type} (g : κ → W.A) (w : κ → ℤ), (∀ i, g i ∈ W.gr (w i)) →
          RingHom.ker qh = Ideal.span (Set.range fun i => (g i : R)) → M2 W.gr (Ideal.span (Set.range g)) →
          ∀ f : S →ₐ[c.O] PadicAlgCl l, IsLocPt f → ∀ D ∈ PtDer (f.comp (qh.comp W.A.val)) (PadicAlgCl l), (∀ y ∈ Ideal.span (Set.range g), D y = 0) →
            ∃ F : S →ₐ[c.O] DualNumber (PadicAlgCl l), dualFst F = f ∧ ∀ y : W.A, (F (qh y)).snd = D y := by sorry
