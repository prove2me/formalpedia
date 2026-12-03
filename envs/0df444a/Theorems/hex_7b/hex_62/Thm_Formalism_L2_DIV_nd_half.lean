-- Prove2me | Theorems.hex_7b.hex_62.Thm_Formalism_L2_DIV_nd_half
-- name    : Formalism.L2.DIV.nd_half
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:01:33.986748+00:00
-- url     : https://prove2.me/theorems/7b6295ee-3bb8-5cff-a79d-382946ad0067
-- title:
--   DIV: nd half
-- statement:
--   The DIV construction uses the nd half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NabDual.lean#L31-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NabDual.lean#L31-L68

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_91.hex_c4.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NabDual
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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.DIV.nd_half (lam : ι → DomWeight n) (T T' : Submodule (𝓞 K) (Pol K ι n))
    (G : ι → GL (Fin n) K) (M : ι → Submodule (𝓞 K) (Fin n → K))
    (hdesc : ∀ F : Pol K ι n, F ∈ transLat lam T M ↔
      MvPolynomial.map (starRingEnd K) F ∈ transLat lam T (fun τ => bcLat (starRingEnd K) (M τ)))
    (hdual : ∀ x : Pol K ι n, x ∈ VV K lam →
      (x ∈ transLat lam T' (fun τ => dualFr (bcLat (starRingEnd K) (M τ))) ↔
        ∀ y ∈ transLat lam T (fun τ => bcLat (starRingEnd K) (M τ)), y ∈ VV K lam →
          pairB lam x y ∈ (1 : Submodule (𝓞 K) K)))
    (x : VV K lam) :
    x ∈ Formalism.HermitianLatticesTheory.dual (pairK lam fun τ => ((G τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
        ((transLat lam T M).comap ((VV K lam).subtype.restrictScalars (𝓞 K))) ↔
      (x : Pol K ι n) ∈ transLat lam T' (fun τ => hdualFr ((G τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (M τ)) := by sorry
