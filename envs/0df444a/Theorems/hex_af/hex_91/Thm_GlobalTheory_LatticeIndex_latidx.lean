-- Prove2me | Theorems.hex_af.hex_91.Thm_GlobalTheory_LatticeIndex_latidx
-- name    : GlobalTheory.LatticeIndex.latidx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:59:57.512953+00:00
-- url     : https://prove2.me/theorems/af91046a-b177-57a6-bbfd-35945eb5128f
-- title:
--   Lattice Index: latidx
-- statement:
--   The Lattice Index construction uses the latidx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L410-L487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L410-L487

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex

theorem GlobalTheory.LatticeIndex.latidx (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (c : Coeff l)
    (n : ℕ) (Λ : GenLat E n) (N M ℓ : ℕ) (_ : Λ.Unimod) (hL : Λ.LevOK N M) (hl : ℓ.Prime) (A : Adapt Λ N ℓ) :
    ((Algebra.norm ℤ A.q.det).natAbs ^ (Dw.p + Dw.q)).factorization ℓ = (Λ.mIdx N (Dw.p + Dw.q)).factorization ℓ ∧
    Λ.mIdx N (Dw.p + Dw.q) ≠ 0 ∧ ∀ (β : c.F), β ≠ 0 → BetaIs (Dw := Dw) c Λ β → ∀ (T : CDVR) (io : c.F →+* T.Fr),
    ¬ IsUnit (ℓ : T.V) → vV T.V (io (∏ τ : E →+* ℂ, embK c τ A.p.det ^ Dw.mult τ)) = vV T.V (io β) ∧ A.p.det ≠ 0 := by sorry
