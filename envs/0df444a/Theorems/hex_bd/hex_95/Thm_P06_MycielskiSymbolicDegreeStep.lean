-- Prove2me | Theorems.hex_bd.hex_95.Thm_P06_MycielskiSymbolicDegreeStep
-- name    : P06_MycielskiSymbolicDegreeStep
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T17:06:05.465725+00:00
-- url     : https://prove2.me/theorems/bd959526-b212-5a53-99f2-6dcf077ecb60
-- title:
--   Source-specialization identities and conditional Mycielski degree step
-- statement:
--   For q≥2, suppose all apex, vertex, and symbolic row/edge source input polynomials have total degree at most one, and each already-recolored old coefficient Q has total degree at most 3(d−1). Holding Q fixed, the displayed source-parametric composition equals zero when all sources and the apex source are zero. If the supplied old-certificate identities hold in every deleted-color chart, its native source specialization equals one. Under the stated degree assumptions its total degree before source specialization is at most 3(d−1)+3q+2. This is one conditional finite-index composition step: the old certificate and degree bound on its transformed coefficients are assumptions. It does not establish how those coefficients are generated, a full iterated graph certificate, independent source-slot encodings, shared circuit size, or running time.
-- source:
--   One-step degree refinement of the public actual Mycielski guarded source composition.

import Definitions.hex_4e.hex_eb.Def_P06_MycielskiSymbolicDegreeStepModel
open P06ActualMycielskiSlotStep Mycielski.SymbolicDegreeStep

theorem P06_MycielskiSymbolicDegreeStep {V E : Type} [Fintype V] [Fintype E]
    {q : Nat} (hq : 2 ≤ q) (w : Nat → P) (x y : V → Nat → P)
    (left right : E → V) (src : Sources V E q)
    (hw : ∀ a, (w a).totalDegree ≤ 1)
    (hx : ∀ v a, (x v a).totalDegree ≤ 1)
    (hy : ∀ v a, (y v a).totalDegree ≤ 1) (hsrc : src.Linear)
    (apexSource : P) (hApex : apexSource.totalDegree ≤ 1)
    (Q : Nat → Slot V E q → P) (d : Nat)
    (hQ : ∀ a, a ≤ q → ∀ i, (Q a i).totalDegree ≤ 3 * (d - 1))
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot V E q, Q a i * oldClause q x y left right a i) = 1) :
    symbolicCertificate q w x y left right (zeroSources q) 0 Q = 0 ∧
    symbolicCertificate q w x y left right (nativeSources q w x y left right)
      (apexCoverage (q + 1) w) Q = 1 ∧
    (symbolicCertificate q w x y left right src apexSource Q).totalDegree ≤
      3 * (d - 1) + 3 * q + 2 := by sorry
