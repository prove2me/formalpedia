-- Prove2me | Theorems.hex_5f.hex_38.Thm_GlobalTheory_T_jet_order_one_tangent_decomp
-- name    : GlobalTheory.T.jet_order_one_tangent_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:50:00.185686+00:00
-- url     : https://prove2.me/theorems/5f3807ac-0338-5325-9589-9b8a8bf3cf5d
-- title:
--   T: jet order one tangent decomp
-- statement:
--   The T construction uses the jet order one tangent decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetOrderOneTangentDecompStatement.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetOrderOneTangentDecompStatement.lean#L19-L25

import Mathlib
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetOrderOneTangentDecomp
import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_80.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetOrderOneTangentDecompStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jet_order_one_tangent_decomp : ∀ {S : Type} [CommRing S] {ρ : Type} [Fintype ρ] [DecidableEq ρ],
    (∀ r : ρ, (jetTrunc : Jet S ρ (0 + 1) →ₐ[S] Jet S ρ 0) (Ideal.Quotient.mk _ (MvPolynomial.X r)) = 0) ∧
    ∀ p : Jet S ρ (0 + 1), (jetTrunc : Jet S ρ (0 + 1) →ₐ[S] Jet S ρ 0) p = 0 →
      (∀ r, ((jetTan r : Jet S ρ (0 + 1) →ₐ[S] DualNumber S) p).fst = 0) ∧
      p = ∑ r, ((jetTan r : Jet S ρ (0 + 1) →ₐ[S] DualNumber S) p).snd •
        (Ideal.Quotient.mk _ (MvPolynomial.X r) : Jet S ρ (0 + 1)) := by sorry
