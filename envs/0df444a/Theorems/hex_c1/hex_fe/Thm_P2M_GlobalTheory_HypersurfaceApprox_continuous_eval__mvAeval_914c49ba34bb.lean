-- Prove2me | Theorems.hex_c1.hex_fe.Thm_P2M_GlobalTheory_HypersurfaceApprox_continuous_eval__mvAeval_914c49ba34bb
-- name    : P2M_GlobalTheory_HypersurfaceApprox_continuous_eval__mvAeval_914c49ba34bb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:28:38.117797+00:00
-- url     : https://prove2.me/theorems/c1fe9990-a356-583a-bc4e-99bd03bd4b5e
-- title:
--   P2 M Global Theory Hypersurface Approx continuous eval  mv Aeval 914c49ba34bb: P2 M Global Theory Hypersurface Approx continuous eval  mv Aeval 914c49ba34bb
-- statement:
--   The P2 M Global Theory Hypersurface Approx continuous eval  mv Aeval 914c49ba34bb construction uses the P2 M Global Theory Hypersurface Approx continuous eval  mv Aeval 914c49ba34bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicAlgebraicApproximation.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicAlgebraicApproximation.lean#L14-L21

import Mathlib
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicAlgebraicApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Topology
open GlobalTheory GlobalTheory.HypersurfaceApprox

theorem P2M_GlobalTheory_HypersurfaceApprox_continuous_eval__mvAeval_914c49ba34bb {K : Type*} [CommRing K] {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [Algebra K R] {d : ℕ}
    (Q : Polynomial (MvPolynomial (Fin d) K)) :
    Continuous (fun yz : (Fin d → R) × R =>
      Polynomial.eval₂ (MvPolynomial.aeval yz.1).toRingHom yz.2 Q) := by sorry

alias «GlobalTheory».«HypersurfaceApprox».«continuous_eval₂_mvAeval» := P2M_GlobalTheory_HypersurfaceApprox_continuous_eval__mvAeval_914c49ba34bb
