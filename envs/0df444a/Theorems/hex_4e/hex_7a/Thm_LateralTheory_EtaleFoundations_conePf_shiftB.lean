-- Prove2me | Theorems.hex_4e.hex_7a.Thm_LateralTheory_EtaleFoundations_conePf_shiftB
-- name    : LateralTheory.EtaleFoundations.conePf.shiftB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:31:38.549341+00:00
-- url     : https://prove2.me/theorems/4e7a28f1-3f99-4533-898f-0ef199dca61b
-- title:
--   cone Pf: shift B
-- statement:
--   The cone Pf construction uses the shift B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L197-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L197-L206

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.conePf
noncomputable section
open scoped TensorProduct DirectSum
variable {R : Type} [CommRing R]
variable {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')

theorem LateralTheory.EtaleFoundations.conePf.shiftB (U : Scheme.{0}) (p1 p2 w : ℤ) (hp : p1 + p2 = w) (k : ℤ) (hk : k = p1) (h1 : k + p2 = w)
    (h3 : p1 + 1 + -1 = k) (a : Sec ((mappingCone f).X p1) U) (b : Sec (J.X p2) U) :
    DirectSum.lof (ULift.{1} R) _ (fun p : {p : ℤ × ℤ // p.1 + p.2 = w} =>
      Sec ((mappingCone f).X p.1.1) U ⊗[ULift.{1} R] Sec (J.X p.1.2) U) ⟨(k, p2), h1⟩
      (Sec.map ((mappingCone.inl f).v (p1 + 1) k h3) (Sec.map ((mappingCone.fst f).1.v p1 (p1 + 1) rfl) a) ⊗ₜ b) =
    DirectSum.lof (ULift.{1} R) _ (fun p : {p : ℤ × ℤ // p.1 + p.2 = w} =>
      Sec ((mappingCone f).X p.1.1) U ⊗[ULift.{1} R] Sec (J.X p.1.2) U) ⟨(p1, p2), hp⟩
      (Sec.map ((mappingCone.fst f).1.v p1 (p1 + 1) rfl ≫ (mappingCone.inl f).v (p1 + 1) p1 (by omega)) a ⊗ₜ b) := by sorry
