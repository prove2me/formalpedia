-- Prove2me | Theorems.hex_5d.hex_a2.Thm_LateralTheory_EtaleFoundations_GenIsoSurjRootPf_alg_prim_pow
-- name    : LateralTheory.EtaleFoundations.GenIsoSurjRootPf.alg_prim_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:56:09.18699+00:00
-- url     : https://prove2.me/theorems/5da21fdc-ffa3-591a-b670-005505ee1e94
-- title:
--   Gen Iso Surj Root Pf: alg prim pow
-- statement:
--   The Gen Iso Surj Root Pf construction uses the alg prim pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistGeneratorRestrictionAndRootChangeH.lean#L68-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistGeneratorRestrictionAndRootChangeH.lean#L68-L109

import Definitions.hex_5a.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistLocalGenerationAndRootCompatOfPart
import Definitions.hex_8d.hex_b0.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorRestrictionAndRootChangeH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoSurjRootPf

theorem LateralTheory.EtaleFoundations.GenIsoSurjRootPf.alg_prim_pow {A : Type} [CommRing A] (q : ℕ) [NeZero q] (hq : IsUnit (q : A)) (ζ ξ : A)
    (hζ : Polynomial.aeval ζ (Polynomial.cyclotomic q ℤ) = 0) (hξ : Polynomial.aeval ξ (Polynomial.cyclotomic q ℤ) = 0)
    {K : Type} [Field K] (f : A →+* K) : ∃ (a : (ZMod q)ˣ) (s : A), f s ≠ 0 ∧ s * (ξ - ζ ^ (a : ZMod q).val) = 0 := by sorry
