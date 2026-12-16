-- Prove2me | Theorems.hex_d9.hex_6b.Thm_GlobalTheory_FlagEmb_CauchyBinet_pair_zero
-- name    : GlobalTheory.FlagEmb.CauchyBinet.pair_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:19:23.136479+00:00
-- url     : https://prove2.me/theorems/d96b096b-dcb7-597a-a295-9feaa90c56e6
-- title:
--   Cauchy Binet: pair zero
-- statement:
--   The Cauchy Binet construction uses the pair zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CauchyBinetPluckerAndCellCoordinates.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CauchyBinetPluckerAndCellCoordinates.lean#L62-L73

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_5e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.CauchyBinet
variable {T : Type} {m : T → ℕ} {S : Type} [CommRing S] {M : ℕ} {D c : Let m → Fin (M + 1) → S}

theorem GlobalTheory.FlagEmb.CauchyBinet.pair_zero (h : LeftInv D c) (w : Pm m) (x : CellVar m → S) (y z : Let m) (hne : y ≠ z)
    (hle : (y.2 : ℕ) ≤ z.2) : ∑ r, D (wLet w y) r * cellVec c w x z r = 0 := by sorry
