-- Prove2me | Theorems.hex_be.hex_72.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InterlacingEquivariance_brAt_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance.brAt_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:35.029286+00:00
-- url     : https://prove2.me/theorems/be72361f-8f69-524b-a2a3-7b11a67c9c8b
-- title:
--   Interlacing Equivariance: br At eq
-- statement:
--   The Interlacing Equivariance construction uses the br At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/InterlacingEquivariance.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/InterlacingEquivariance.lean#L100-L104

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col

theorem GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance.brAt_eq {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
    (lam : ι → DomWeight N) (sg : ι → DomWeight n) (t : ι → Kˣ) :
    Br.brAt hN lam sg (fun τ => (t τ : K)) =
      ((∏ τ, t τ ^ (-((∑ i, (lam τ).w i) - ∑ i, (sg τ).w i)) : Kˣ) : K) • Br.brStd hN lam sg := by sorry
