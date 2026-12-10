-- Prove2me | Theorems.hex_6e.hex_fa.Thm_GlobalTheory_JetOneTan_jetOne_tan_span
-- name    : GlobalTheory.JetOneTan.jetOne_tan_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:58:24.642627+00:00
-- url     : https://prove2.me/theorems/6efa50a1-3962-5bf7-a746-91fae677b451
-- title:
--   Jet One Tan: jet One tan span
-- statement:
--   The Jet One Tan construction uses the jet One tan span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetOrderOneTangentDecomp.lean#L19-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetOrderOneTangentDecomp.lean#L19-L69

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_bf.hex_23.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqTan
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetOrderOneTangentDecomp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.JetOneTan

theorem GlobalTheory.JetOneTan.jetOne_tan_span : ∀ {S : Type} [CommRing S] {ρ : Type} [Fintype ρ] [DecidableEq ρ],
    (∀ r : ρ, (jetTrunc : Jet S ρ (0 + 1) →ₐ[S] Jet S ρ 0) (Ideal.Quotient.mk _ (MvPolynomial.X r)) = 0) ∧
    ∀ p : Jet S ρ (0 + 1), (jetTrunc : Jet S ρ (0 + 1) →ₐ[S] Jet S ρ 0) p = 0 →
      (∀ r, ((jetTan r : Jet S ρ (0 + 1) →ₐ[S] DualNumber S) p).fst = 0) ∧
      p = ∑ r, ((jetTan r : Jet S ρ (0 + 1) →ₐ[S] DualNumber S) p).snd •
        (Ideal.Quotient.mk _ (MvPolynomial.X r) : Jet S ρ (0 + 1)) := by sorry
