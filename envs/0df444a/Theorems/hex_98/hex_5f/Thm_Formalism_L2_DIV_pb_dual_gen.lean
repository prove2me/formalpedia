-- Prove2me | Theorems.hex_98.hex_5f.Thm_Formalism_L2_DIV_pb_dual_gen
-- name    : Formalism.L2.DIV.pb_dual_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:12:46.442311+00:00
-- url     : https://prove2.me/theorems/985f90e9-cd39-5cd6-a7e4-2de85d4a2ebd
-- title:
--   DIV: pb dual gen
-- statement:
--   The DIV construction uses the pb dual gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairBDual.lean#L119-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairBDual.lean#L119-L178

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.DIV.pb_dual_gen (lam : ι → DomWeight n) (T T' : Submodule (𝓞 K) (Pol K ι n))
    (hTV : ∀ x ∈ T, x ∈ VV K lam) (hTV' : ∀ x ∈ T', x ∈ VV K lam)
    (hdual : ∀ x ∈ VV K lam, (x ∈ T ↔ ∀ y ∈ T', pairB lam x y ∈ (1 : Submodule (𝓞 K) K)))
    (hfg : T'.FG)
    (hInd : ∀ (w : HeightOneSpectrum (𝓞 K)) (M : ι → Submodule (𝓞 K) (Fin n → K)) (B B' : ι → GL (Fin n) K),
      (∀ τ, IsBasisAt w (M τ) (B τ)) → (∀ τ, IsBasisAt w (M τ) (B' τ)) → ∀ F : Pol K ι n,
      (actP lam B⁻¹ F ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T ↔ actP lam B'⁻¹ F ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T))
    (hLoc : ∀ (M : ι → Submodule (𝓞 K) (Fin n → K)), (∀ τ, Submodule.IsLattice K (M τ)) →
      ∀ (w : HeightOneSpectrum (𝓞 K)) (B : ι → GL (Fin n) K), (∀ τ, IsBasisAt w (M τ) (B τ)) →
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (transLat lam T' M) =
        (Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T').map ((actP lam B).restrictScalars (𝓞 K)))
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) (x : Pol K ι n)
    (hx : x ∈ VV K lam) :
    x ∈ transLat lam T (fun τ => dualFr (M τ)) ↔
      ∀ y ∈ transLat lam T' M, y ∈ VV K lam → pairB lam x y ∈ (1 : Submodule (𝓞 K) K) := by sorry
