-- Prove2me | Theorems.hex_c3.hex_64.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_nvl_tower
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.nvl_tower
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:57:13.491168+00:00
-- url     : https://prove2.me/theorems/c3641c2b-8581-5539-96f9-671ea4111bd2
-- title:
--   Lift: nvl tower
-- statement:
--   The Lift construction uses the nvl tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L179-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L179-L198

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {R : Type} [CommRing R] (I : Ideal R)
  (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
  (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left)
  (hβ : ∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e))
  (N : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (N e) ((N (e + 1)).pull (β e)))
  (hN : ∀ e, (N e).IsLB ∧ (v e).IsGen)
  {ι : Type} (D : ∀ e, Finset ι → (Y e).left.Opens)

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.nvl_tower (hD : ∀ e S, β e ⁻¹ᵁ D (e + 1) S = D e S) (a : ℤ) (S : Finset ι)
    (x : ∀ e, SecOn (pw (N e) a) (D e S))
    (hx : ∀ e, red I Y N D β hβ v hN (fun e S => (hD e S).ge) a e S (SecOnR.of _ _ _ (x (e + 1))) =
      SecOnR.of _ _ _ (x e))
    (O : ∀ e, (Y e).left.Opens) (hO : ∀ e, β e ⁻¹ᵁ O (e + 1) = O e) (h0 : nvl (x 0) = O 0) (e : ℕ) :
    nvl (x e) = O e := by sorry
