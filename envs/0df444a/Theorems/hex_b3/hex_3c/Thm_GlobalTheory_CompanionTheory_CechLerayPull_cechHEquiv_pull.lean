-- Prove2me | Theorems.hex_b3.hex_3c.Thm_GlobalTheory_CompanionTheory_CechLerayPull_cechHEquiv_pull
-- name    : GlobalTheory.CompanionTheory.CechLerayPull.cechHEquiv_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:34:11.442515+00:00
-- url     : https://prove2.me/theorems/b33c8c3c-6940-54e1-9e1a-7b254762634c
-- title:
--   Cech Leray Pull: cech HEquiv pull
-- statement:
--   The Cech Leray Pull construction uses the cech HEquiv pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoverSystemCechPullNatural.lean#L12-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoverSystemCechPullNatural.lean#L12-L34

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_60.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveResolutionLiftPushforward
import Definitions.hex_b7.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechH0PullCompatStatement
import Definitions.hex_e6.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechConnectingPullNaturalStatement
import Definitions.hex_ee.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechSheafCohomologyPullCompatStatement
import Definitions.hex_9f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverSystemCechPullNatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechLerayPull

theorem GlobalTheory.CompanionTheory.CechLerayPull.cechHEquiv_pull {X Y : TopCat.{0}} (f : X ⟶ Y) {BY : Opens Y → Prop}
    {GoodY : ∀ {κ : Type}, Opens Y → (κ → Opens Y) → Prop} {BX : Opens X → Prop}
    {GoodX : ∀ {κ : Type}, Opens X → (κ → Opens X) → Prop} (hCY : IsCoverSystem BY GoodY) (hCX : IsCoverSystem BX GoodX)
    {κ ι : Type} (V : κ → Opens Y) (hV : iSup V = ⊤) (hVB : ∀ {n : ℕ} (i : Fin (n + 1) → κ), BY (inter V i))
    (U : ι → Opens X) (hU : iSup U = ⊤) (hUB : ∀ {n : ℕ} (i : Fin (n + 1) → ι), BX (inter U i)) (τ : ι → κ)
    (hτ : ∀ i, U i ≤ (Opens.map f).obj (V (τ i))) : ∀ (n : ℕ) {G : AbSheaf Y} {G' : AbSheaf X}
    (hG : GoodAcyclic BY GoodY G) (hG' : GoodAcyclic BX GoodX G') (φ : G ⟶ (push f).obj G') (x : GroundTheory.Arith.SchemeCoh.cechH G.obj V n),
    (cechHEquiv hCX U hU hUB n G' hG' : GroundTheory.Arith.SchemeCoh.cechH G'.obj U n ≃+ Sheaf.H.{0} G' n) (cechPullH f φ.hom V U τ hτ n x) =
      hPull f φ n ((cechHEquiv hCY V hV hVB n G hG : GroundTheory.Arith.SchemeCoh.cechH G.obj V n ≃+ Sheaf.H.{0} G n) x)
  := by sorry
