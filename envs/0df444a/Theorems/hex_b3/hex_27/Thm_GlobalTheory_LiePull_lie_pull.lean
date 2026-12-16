-- Prove2me | Theorems.hex_b3.hex_27.Thm_GlobalTheory_LiePull_lie_pull
-- name    : GlobalTheory.LiePull.lie_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T22:55:33.107594+00:00
-- url     : https://prove2.me/theorems/b3273454-19bc-5f7d-8c4e-f7bfc0b542a6
-- title:
--   Lie Pull: lie pull
-- statement:
--   The Lie Pull construction uses the lie pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedMapSendsChartOpens.lean#L58-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedMapSendsChartOpens.lean#L58-L109

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_b9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedMapSendsChartOpens
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.LiePull

theorem GlobalTheory.LiePull.lie_pull : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l l' : Level H) (Xo : Moduli D l)
    (Xo' : Moduli D l') (c : Coeff l) (c' : Coeff l') (O O' : Type) [CommRing O] [CommRing O'] (β : O →+* c.F)
    (β' : O' →+* c'.F) (Z : Model Xo c β) (Z' : Model Xo' c' β') (σ : 𝓞 E ≃+* 𝓞 E) (π : Z'.X ⟶ Z.X)
    (mu : TwMap σ Z'.t Z.t π), σ H.w0 = H.w0 → ∀ (M : GlobalTheory.Reg.MChart Z) (U' : Z'.X.Opens) (hU' : IsAffineOpen U'),
    U' ≤ π ⁻¹ᵁ M.U → ∃ (v₀ : Fin M.n → (Sp (DualNumber Γ(Z'.X, U')) ⟶ Z'.t.G.left))
      (ρ : 𝓞 E → Matrix (Fin M.n) (Fin M.n) Γ(Z'.X, U')),
      ∀ (R' : Type) [CommRing R'] (f : Γ(Z'.X, U') →+* R') (t' : SAB H (Sp R'))
        (m : SABMap t' Z'.t (spMap f ≫ hU'.fromSpec)), ∃ v' : Fin M.n → (epsR R' ⟶ t'.G),
        (∀ j, (v' j).left ≫ m.φ = spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR f) ≫ v₀ j) ∧ IsLieBasis v' ∧
          ∀ a j, IsLieComb (fun i => f (ρ a i j)) v' (v' j ≫ t'.act.act a) := by sorry
