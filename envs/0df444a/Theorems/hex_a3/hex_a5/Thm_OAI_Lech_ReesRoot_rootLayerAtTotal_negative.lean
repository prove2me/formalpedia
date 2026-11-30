-- Prove2me | Theorems.hex_a3.hex_a5.Thm_OAI_Lech_ReesRoot_rootLayerAtTotal_negative
-- name    : OAI.Lech.ReesRoot.rootLayerAtTotal_negative
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-27T22:42:41.308996+00:00
-- url     : https://prove2.me/theorems/a3a59fdb-c183-41d9-a313-eb9e5a60e3e7
-- title:
--   OAI.Lech.ReesRoot.rootLayerAtTotal_negative: intermediate lemma from OpenAI, Lech's multiplicity conjecture (result family 194)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Lech.dutta_domain`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Lech's multiplicity conjecture (result family 194)*, OpenAI Math Release, September 23, 2026, result family 194, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0), ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Lech.ReesRoot`, with `open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂`, `open ProductSourceCover`):
--
--   ```lean
--   theorem rootLayerAtTotal_negative (r : Fin n → ℤ) (hr : RootPositions n s r)
--       (hb : ∀ p,p < -(n+1:ℤ) ∨ 0<p → IsZero (F.X p))
--       (l : ℤ) (hl : l<0) (k : ℤ) (hk : k < -1) :
--       ell.zeroClass (((rootLayerAt I z hz F s hd r l).total (.up ℤ)).homology k)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Lech.TorsionLength` (definitions bundle `OAIQ032L000` of this split); `OAI.Lech.ProductSourceCover.Chart` and `OAI.Lech.ProductSourceCover.RootPositions` (definitions bundle `OAIQ032L007` of this split); `OAI.Lech.TorsionLength.DirectSumZero` and `OAI.Lech.TorsionLength.zeroClass` (definitions bundle `OAIQ032L017` of this split); `OAI.Lech.ReesRoot.rootLayerAt` (definitions bundle `OAIQ032L038` of this split).
--
--   **Used by.** The proof of `OAI.Lech.ReesRoot.rootTotal_pure` of this split imports it.
-- source:
--   OpenAI, Lech's multiplicity conjecture (result family 194), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 194; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Lechs-multiplicity-conjecture-September-23-2026/paper.pdf; Apache License 2.0)

import Mathlib
import Definitions.hex_ed.hex_86.Def_OAIQ032L038

section

attribute [-instance] _root_.OAI.Lech.BicomplexTotal.diagonal_additive _root_.OAI.Lech.BicomplexTotal.diagonal_preservesFiniteColimits _root_.OAI.Lech.BicomplexTotal.diagonal_preservesFiniteLimits _root_.OAI.Lech.FrobeniusIntermediate.instCharPSubtypeMemSubring_solutions _root_.OAI.Lech.Koszul.single_linear _root_.OAI.Lech.PerfectDomainStages.domainAlgebra _root_.OAI.Lech.RootTower.perfectAlgebra _root_.OAI.Lech.RootTower.perfectBaseAlgebra _root_.OAI.Lech.RootTower.perfectDomain _root_.OAI.Lech.RootTower.perfectFractionAlgebra _root_.OAI.Lech.RootTower.perfectNormal _root_.OAI.Lech.RootTower.perfectOriginalAlgebra _root_.OAI.Lech.RootTower.powerSeriesCharP _root_.OAI.Lech.extendScalars_additive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace Lech.ReesRoot
open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open ProductSourceCover
universe u
variable {R : Type u} [CommRing R] (I : Ideal R) {n : ℕ} [LinearOrder (Chart n)]
  (z : Fin (n+1) → R) (hz : ∀ j,z j∈I) (m : Fin n → ℤ)
  (hgen : Ideal.span (Set.range z)=I) (ell : TorsionLength I) (hds : ell.DirectSumZero)
  (hmu : ell.value (ModuleCat.of R (R ⧸ I))≠⊤)
  (ha : ∀ a : ℕ,0<a → ell.value (ModuleCat.of R
    (R ⧸ Ideal.span (Set.range (fun i => z i^a))))=a^(n+1) • ell.value (ModuleCat.of R (R ⧸ I)))
  (F : CochainComplex (ModuleCat.{u} R) ℤ) (h s : ℕ)
  (hd : ∀ p : ℤ, (F.d p (p+1)).hom.range ≤ I^s • (⊤ : Submodule R (F.X (p+1))))
  (b : ℤ → ℕ) (B : ∀ p,Module.Basis (Fin (b p)) R (F.X p))
  (hflat : ∀ p,Module.Flat R (F.X p))

include hgen hds hmu ha B hflat in

theorem rootLayerAtTotal_negative (r : Fin n → ℤ) (hr : RootPositions n s r)
    (hb : ∀ p,p < -(n+1:ℤ) ∨ 0<p → IsZero (F.X p))
    (l : ℤ) (hl : l<0) (k : ℤ) (hk : k < -1) :
    ell.zeroClass (((rootLayerAt I z hz F s hd r l).total (.up ℤ)).homology k) := by
  sorry
end Lech.ReesRoot

end

end OAI
end
